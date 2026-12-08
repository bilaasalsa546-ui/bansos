import tkinter as tk
from tkinter import ttk, messagebox, filedialog
import sqlite3
import csv
import hashlib
import secrets
from datetime import datetime

APP_TITLE = "BANSOS MOORA | Sistem Pendukung Keputusan"
DB_NAME = "bansos_smart.db"  # Tetap memakai database lama agar data penerima tidak hilang.

# Bobot awal (total 100). Bobot dan skala dapat disesuaikan dengan kebijakan
# program bantuan setempat. Nilai MOORA adalah skor preferensi, bukan ukuran
# nilai manusia atau penetapan kelayakan secara otomatis.
DEFAULT_WEIGHTS = {
    "Umur": 10,
    "Pekerjaan": 10,
    "Pendapatan": 20,
    "Status Perkawinan": 10,
    "Kondisi Rumah": 15,
    "Pendidikan": 5,
    "Disabilitas": 10,
    "Aset": 10,
    "Jumlah Tanggungan": 10,
}

# Skor utilitas 0-100. Skor kategori ini adalah contoh awal dan sebaiknya
# ditinjau bersama petugas/aturan resmi sebelum digunakan.
OPTIONS = {
    "Pekerjaan": {
        "Tidak bekerja": 100, "Pekerja informal": 85, "Buruh harian": 80,
        "Petani/nelayan kecil": 75, "Wiraswasta kecil": 65,
        "Karyawan": 45, "PNS/pekerjaan tetap": 20
    },
    "Status Perkawinan": {
        "Janda/Duda": 100, "Menikah": 70, "Belum menikah": 40
    },
    "Kondisi Rumah": {
        "Tidak layak": 100, "Kurang layak": 80, "Semi permanen": 60,
        "Layak": 30, "Sangat layak": 10
    },
    "Pendidikan": {
        "Tidak sekolah": 100, "SD": 80, "SMP": 60,
        "SMA/SMK": 40, "Diploma/Sarjana": 20
    },
    "Disabilitas": {"Ya": 100, "Tidak": 0},
    "Aset": {
        "Tidak memiliki aset produktif": 100, "Aset sangat terbatas": 80,
        "Aset terbatas": 60, "Aset sedang": 30, "Aset tinggi": 0
    }
}

def age_score(age):
    if age >= 60: return 100
    if age >= 50: return 80
    if age >= 40: return 60
    if age >= 30: return 40
    return 20

def income_score(income):
    # Pendapatan adalah cost: makin rendah pendapatan, makin tinggi utilitas.
    if income <= 500000: return 100
    if income <= 1000000: return 80
    if income <= 1500000: return 60
    if income <= 2500000: return 40
    if income <= 4000000: return 20
    return 0

def dependent_score(count):
    return min(100, max(0, count * 20))

def moora_matrix_value(record):
    # Skor kategori 0-100 adalah skala contoh untuk kriteria benefit.
    # Pendapatan memakai nilai rupiah asli dan diperlakukan sebagai cost.
    return {
        "Umur": age_score(record["umur"]),
        "Pekerjaan": OPTIONS["Pekerjaan"][record["pekerjaan"]],
        "Pendapatan": float(record["pendapatan"]),
        "Status Perkawinan": OPTIONS["Status Perkawinan"][record["status"]],
        "Kondisi Rumah": OPTIONS["Kondisi Rumah"][record["rumah"]],
        "Pendidikan": OPTIONS["Pendidikan"][record["pendidikan"]],
        "Disabilitas": OPTIONS["Disabilitas"][record["disabilitas"]],
        "Aset": OPTIONS["Aset"][record["aset"]],
        "Jumlah Tanggungan": dependent_score(record["tanggungan"]),
    }

BENEFIT_CRITERIA = [
    "Umur", "Pekerjaan", "Status Perkawinan", "Kondisi Rumah",
    "Pendidikan", "Disabilitas", "Aset", "Jumlah Tanggungan"
]
COST_CRITERIA = ["Pendapatan"]

def calculate_moora(records, weights):
    """MOORA: normalisasi vektor, pembobotan, lalu benefit dikurangi cost."""
    if not records:
        return []
    total_weight = sum(float(v) for v in weights.values())
    if total_weight <= 0:
        raise ValueError("Total bobot harus lebih dari 0.")
    matrix = [moora_matrix_value(r) for r in records]
    criteria = list(weights.keys())
    denominators = {
        c: sum(row[c] ** 2 for row in matrix) ** 0.5 for c in criteria
    }
    results = []
    for record, row in zip(records, matrix):
        normalized = {
            c: (row[c] / denominators[c] if denominators[c] else 0.0)
            for c in criteria
        }
        weighted = {
            c: normalized[c] * (float(weights[c]) / total_weight)
            for c in criteria
        }
        benefit_total = sum(weighted[c] for c in BENEFIT_CRITERIA)
        cost_total = sum(weighted[c] for c in COST_CRITERIA)
        score = benefit_total - cost_total
        results.append((record, round(score, 6), {
            "normalized": normalized,
            "weighted": weighted,
            "benefit": benefit_total,
            "cost": cost_total,
            "raw": row,
        }))
    return sorted(results, key=lambda item: item[1], reverse=True)

class BansosApp:
    def __init__(self, root):
        self.root = root
        self.root.title(APP_TITLE)
        self.root.geometry("1320x820")
        self.root.minsize(1120, 700)
        self.root.configure(bg="#F4F7FB")
        self.conn = sqlite3.connect(DB_NAME)
        self.conn.row_factory = sqlite3.Row
        self.selected_id = None
        self.weights = DEFAULT_WEIGHTS.copy()
        self.shell = None
        self.login_frame = None
        self.current_user = None
        self.setup_db()
        self.setup_style()
        self.show_login()

    def setup_db(self):
        self.conn.execute("""
            CREATE TABLE IF NOT EXISTS penerima (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                nama TEXT NOT NULL,
                alamat TEXT NOT NULL,
                umur INTEGER NOT NULL,
                pekerjaan TEXT NOT NULL,
                pendapatan INTEGER NOT NULL,
                status TEXT NOT NULL,
                rumah TEXT NOT NULL,
                pendidikan TEXT NOT NULL,
                disabilitas TEXT NOT NULL,
                aset TEXT NOT NULL,
                tanggungan INTEGER NOT NULL,
                created_at TEXT NOT NULL
            )
        """)
        self.conn.execute("""
            CREATE TABLE IF NOT EXISTS users (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                username TEXT NOT NULL UNIQUE,
                salt TEXT NOT NULL,
                password_hash TEXT NOT NULL,
                created_at TEXT NOT NULL
            )
        """)
        # Akun awal untuk pertama kali masuk. Password disimpan dalam bentuk hash.
        existing = self.conn.execute("SELECT COUNT(*) FROM users").fetchone()[0]
        if existing == 0:
            salt = secrets.token_hex(16)
            password_hash = hashlib.pbkdf2_hmac(
                "sha256", "admin123".encode("utf-8"), bytes.fromhex(salt), 200000
            ).hex()
            self.conn.execute(
                "INSERT INTO users (username, salt, password_hash, created_at) VALUES (?, ?, ?, ?)",
                ("admin", salt, password_hash, datetime.now().isoformat(timespec="seconds"))
            )
        self.conn.commit()

    def hash_password(self, password, salt):
        return hashlib.pbkdf2_hmac(
            "sha256", password.encode("utf-8"), bytes.fromhex(salt), 200000
        ).hex()

    def show_login(self):
        if self.shell is not None:
            self.shell.destroy()
            self.shell = None
        if self.login_frame is not None:
            self.login_frame.destroy()
        self.root.title("Login | " + APP_TITLE)
        self.root.geometry("520x600")
        self.root.minsize(460, 540)
        self.root.configure(bg="#F4F7FB")
        self.login_frame = tk.Frame(self.root, bg="#F4F7FB")
        self.login_frame.pack(fill="both", expand=True)
        panel = tk.Frame(self.login_frame, bg="white", padx=42, pady=40,
                         highlightthickness=1, highlightbackground="#E3EAF3")
        panel.place(relx=0.5, rely=0.5, anchor="center", width=390)
        tk.Label(panel, text="✦  BANSOS MOORA", bg="white", fg="#075D98",
                 font=("Segoe UI", 23, "bold")).pack(anchor="w")
        tk.Label(panel, text="SISTEM PENDUKUNG KEPUTUSAN", bg="white", fg="#8A9992",
                 font=("Segoe UI", 8, "bold")).pack(anchor="w", pady=(4, 24))
        tk.Label(panel, text="Selamat Datang!", bg="white", fg="#1D3048",
                 font=("Segoe UI", 18, "bold")).pack(anchor="w")
        tk.Label(panel, text="Masuk untuk melanjutkan ke dashboard.", bg="white", fg="#8493A5",
                 font=("Segoe UI", 9)).pack(anchor="w", pady=(5, 20))
        tk.Label(panel, text="Username", bg="white", fg="#41536B",
                 font=("Segoe UI", 9, "bold")).pack(anchor="w")
        username_var = tk.StringVar()
        username_entry = ttk.Entry(panel, textvariable=username_var, font=("Segoe UI", 10))
        username_entry.pack(fill="x", ipady=5, pady=(6, 15))
        tk.Label(panel, text="Password", bg="white", fg="#41536B",
                 font=("Segoe UI", 9, "bold")).pack(anchor="w")
        password_var = tk.StringVar()
        password_entry = ttk.Entry(panel, textvariable=password_var, show="•", font=("Segoe UI", 10))
        password_entry.pack(fill="x", ipady=5, pady=(6, 18))
        def do_login(event=None):
            username = username_var.get().strip()
            password = password_var.get()
            row = self.conn.execute("SELECT * FROM users WHERE username = ?", (username,)).fetchone()
            if not row or not secrets.compare_digest(self.hash_password(password, row["salt"]), row["password_hash"]):
                messagebox.showerror("Login gagal", "Username atau password salah.")
                password_var.set()
                password_entry.focus_set()
                return
            self.current_user = username
            self.login_frame.destroy()
            self.login_frame = None
            self.root.title(APP_TITLE)
            self.root.geometry("1320x820")
            self.root.minsize(1120, 700)
            self.build_shell()
            self.show_dashboard()
        login_btn = tk.Button(panel, text="LOGIN", command=do_login, bg="#173B63", fg="white",
                              activebackground="#075D98", activeforeground="white", relief="flat",
                              cursor="hand2", font=("Segoe UI", 10, "bold"), pady=11)
        login_btn.pack(fill="x", pady=(3, 12))
        tk.Label(panel, text="Akun awal: admin  |  Password: admin123", bg="white",
                 fg="#8A9992", font=("Segoe UI", 8)).pack(anchor="w")
        password_entry.bind("<Return>", do_login)
        username_entry.bind("<Return>", lambda event: password_entry.focus_set())
        username_entry.focus_set()

    def logout(self):
        if messagebox.askyesno("Logout", "Yakin ingin keluar dari akun ini?"):
            self.current_user = None
            self.show_login()

    def setup_style(self):
        style = ttk.Style()
        try: style.theme_use("clam")
        except tk.TclError: pass
        style.configure("Treeview", background="#FFFFFF", fieldbackground="#FFFFFF",
                        foreground="#263B4D", rowheight=34, borderwidth=0,
                        font=("Segoe UI", 9))
        style.configure("Treeview.Heading", background="#EAF2F8",
                        foreground="#41536B", font=("Segoe UI", 9, "bold"),
                        relief="flat", padding=9)
        style.map("Treeview", background=[("selected", "#D8ECEB")],
                  foreground=[("selected", "#174B55")])
        style.configure("TCombobox", padding=7, font=("Segoe UI", 9))
        style.configure("TEntry", padding=7, font=("Segoe UI", 9))
        style.configure("Vertical.TScrollbar", background="#E2E8F0")

    def build_shell(self):
        # Layout bergaya aplikasi administrasi: top navigation biru,
        # sidebar terang, dan area kerja putih yang rapi.
        self.shell = tk.Frame(self.root, bg="#F4F7FB")
        self.shell.pack(fill="both", expand=True)

        self.topbar = tk.Frame(self.shell, bg="#142B45", height=66)
        self.topbar.pack(side="top", fill="x")
        self.topbar.pack_propagate(False)

        tk.Label(self.topbar, text="◆  BANSOS  /  MOORA",
                 bg="#142B45", fg="#FFFFFF",
                 font=("Segoe UI", 15, "bold")).pack(side="left", padx=(24, 34))

        top_items = [
            ("Beranda", self.show_dashboard),
            ("Kriteria", self.show_settings),
            ("Alternatif", self.show_data),
            ("Perangkingan", self.show_ranking),
            ("Laporan", self.export_ranking),
        ]
        for label, command in top_items:
            tk.Button(self.topbar, text=label, command=command,
                      bg="#142B45", fg="#EAF2F8", activebackground="#203E5E",
                      activeforeground="white", bd=0, relief="flat",
                      cursor="hand2", font=("Segoe UI", 9, "bold"),
                      padx=14, pady=10).pack(side="left", padx=3)

        body = tk.Frame(self.shell, bg="#F4F7FB")
        body.pack(fill="both", expand=True)

        self.sidebar = tk.Frame(body, bg="#FFFFFF", width=235,
                                highlightthickness=1, highlightbackground="#DCE5EF")
        self.sidebar.pack(side="left", fill="y")
        self.sidebar.pack_propagate(False)

        tk.Label(self.sidebar, text="DASHBOARD", bg="#FFFFFF", fg="#8493A5",
                 font=("Segoe UI", 8, "bold")).pack(anchor="w", padx=20, pady=(22, 9))

        self.nav_buttons = {}
        navs = [
            ("⌂", "Dashboard", self.show_dashboard),
            ("▤", "Data Penerima", self.show_data),
            ("＋", "Tambah Penerima", self.add_new),
            ("◈", "Perhitungan MOORA", self.show_calculation),
            ("★", "Hasil Perangkingan", self.show_ranking),
            ("⚙", "Pengaturan Bobot", self.show_settings),
        ]
        for icon, label, command in navs:
            b = tk.Button(
                self.sidebar, text=f"  {icon}    {label}", command=command,
                anchor="w", bd=0, relief="flat", cursor="hand2",
                bg="#FFFFFF", fg="#52647A",
                activebackground="#E7F3F3", activeforeground="#173B63",
                font=("Segoe UI", 10), padx=17, pady=12
            )
            b.pack(fill="x", padx=9, pady=2)
            self.nav_buttons[label] = b

        tk.Frame(self.sidebar, bg="#E4EAF1", height=1).pack(fill="x", padx=18, pady=17)
        tk.Label(self.sidebar, text="PENGGUNA", bg="#FFFFFF", fg="#8493A5",
                 font=("Segoe UI", 8, "bold")).pack(anchor="w", padx=20, pady=(0, 8))
        tk.Label(self.sidebar, text=f"●  {self.current_user}",
                 bg="#FFFFFF", fg="#31465E",
                 font=("Segoe UI", 10, "bold")).pack(anchor="w", padx=20, pady=5)
        tk.Button(self.sidebar, text="↪  Logout", command=self.logout,
                  bg="#FFF1F0", fg="#B94F4A", activebackground="#FCE2E0",
                  activeforeground="#963D38", bd=0, relief="flat",
                  cursor="hand2", font=("Segoe UI", 9, "bold"),
                  anchor="w", padx=17, pady=10).pack(fill="x", padx=10, pady=(10, 4))

        self.main = tk.Frame(body, bg="#F4F7FB")
        self.main.pack(side="left", fill="both", expand=True)

        self.header = tk.Frame(self.main, bg="#FFFFFF", height=76,
                               highlightthickness=1, highlightbackground="#E2E8F0")
        self.header.pack(fill="x")
        self.header.pack_propagate(False)

        self.page_title = tk.Label(self.header, text="Dashboard",
                                   bg="#FFFFFF", fg="#1D3048",
                                   font=("Segoe UI", 18, "bold"))
        self.page_title.pack(side="left", padx=28)

        tk.Label(self.header, text=datetime.now().strftime("%d %B %Y"),
                 bg="#FFFFFF", fg="#8493A5",
                 font=("Segoe UI", 9)).pack(side="right", padx=(8, 22))
        tk.Label(self.header, text=f"Operator: {self.current_user}",
                 bg="#FFFFFF", fg="#526477",
                 font=("Segoe UI", 9, "bold")).pack(side="right", padx=8)

        # Konten halaman berada di area kerja yang terang dan lega.
        self.content = tk.Frame(self.main, bg="#F4F7FB")
        self.content.pack(fill="both", expand=True, padx=28, pady=24)

    def clear_content(self, title):
        for w in self.content.winfo_children(): w.destroy()
        self.page_title.config(text=title)
        for name, b in self.nav_buttons.items():
            b.config(bg="#E7F3F3" if name == title else "#FFFFFF",
                     fg="#173B63" if name == title else "#52647A")

    def card(self, parent, title, value, subtitle, accent):
        box = tk.Frame(parent, bg="white", highlightthickness=1,
                       highlightbackground="#E2E8F0")
        tk.Frame(box, bg=accent, width=5).pack(side="left", fill="y")
        inner = tk.Frame(box, bg="white")
        inner.pack(side="left", fill="both", expand=True, padx=17, pady=14)
        tk.Label(inner, text=title.upper(), bg="white", fg="#8493A5",
                 font=("Segoe UI", 8, "bold")).pack(anchor="w")
        tk.Label(inner, text=str(value), bg="white", fg="#1D3048",
                 font=("Segoe UI", 23, "bold")).pack(anchor="w", pady=(4, 0))
        tk.Label(inner, text=subtitle, bg="white", fg="#9AA7A0",
                 font=("Segoe UI", 8)).pack(anchor="w", pady=(2, 0))
        return box

    def get_records(self):
        rows = self.conn.execute("SELECT * FROM penerima ORDER BY id DESC").fetchall()
        return [dict(r) for r in rows]

    def get_ranked(self):
        return calculate_moora(self.get_records(), self.weights)

    def show_dashboard(self):
        self.clear_content("Dashboard")
        records = self.get_records()
        ranked = self.get_ranked()
        total = len(records)
        average = round(sum(item[1] for item in ranked) / len(ranked), 2) if ranked else 0
        highest = f"{ranked[0][1]:.2f}" if ranked else "0.00"
        top_name = ranked[0][0]["nama"] if ranked else "Belum ada data"

        # Banner sambutan
        welcome = tk.Frame(self.content, bg="#173B63",
                           highlightthickness=0)
        welcome.pack(fill="x", pady=(0, 15))
        welcome_text = tk.Frame(welcome, bg="#173B63")
        welcome_text.pack(side="left", fill="both", expand=True, padx=20, pady=14)
        tk.Label(welcome_text, text=f"Selamat datang, {self.current_user}!",
                 bg="#173B63", fg="#FFFFFF",
                 font=("Segoe UI", 17, "bold")).pack(anchor="w")
        tk.Label(welcome_text,
                 text="Sistem Pendukung Keputusan Penerima Bantuan Sosial • Metode MOORA",
                 bg="#173B63", fg="#D5E2EF",
                 font=("Segoe UI", 9)).pack(anchor="w", pady=(4, 0))
        tk.Label(welcome, text="SPK  |  MOORA",
                 bg="#DDF3EF", fg="#117C78",
                 font=("Segoe UI", 9, "bold"), padx=14, pady=9
                 ).pack(side="right", padx=18, pady=18)

        # Kartu statistik - seluruh angka diambil dari data nyata di database.
        summary = tk.Frame(self.content, bg="#F4F7FB")
        summary.pack(fill="x", pady=(0, 15))
        cards = [
            ("TOTAL PENERIMA", str(total), "Data tersimpan", "#173B63", "●"),
            ("RATA-RATA NILAI", f"{average:.2f}", "Nilai MOORA", "#168A83", "◉"),
            ("NILAI TERTINGGI", highest, "Skor tertinggi", "#C18A45", "★"),
            ("JUMLAH KRITERIA", "9", "Kriteria penilaian", "#6576A8", "▦"),
        ]
        for index, (label, value, note, accent, symbol) in enumerate(cards):
            box = tk.Frame(summary, bg="#FFFFFF", highlightthickness=1,
                           highlightbackground="#E2E8F0")
            box.grid(row=0, column=index, sticky="nsew",
                     padx=(0 if index == 0 else 9, 0))
            summary.grid_columnconfigure(index, weight=1)
            tk.Frame(box, bg=accent, height=4).pack(fill="x")
            inner = tk.Frame(box, bg="#FFFFFF")
            inner.pack(fill="both", expand=True, padx=13, pady=10)
            tk.Label(inner, text=f"{symbol}  {label}", bg="#FFFFFF",
                     fg="#73849A", font=("Segoe UI", 8, "bold")).pack(anchor="w")
            tk.Label(inner, text=value, bg="#FFFFFF", fg="#1D3048",
                     font=("Segoe UI", 21, "bold")).pack(anchor="w", pady=(4, 0))
            tk.Label(inner, text=note, bg="#FFFFFF", fg="#91A0AE",
                     font=("Segoe UI", 8)).pack(anchor="w")

        # Tombol akses cepat
        quick = tk.Frame(self.content, bg="#F4F7FB")
        quick.pack(fill="x", pady=(0, 15))
        tk.Label(quick, text="AKSES CEPAT", bg="#F4F7FB", fg="#52647A",
                 font=("Segoe UI", 9, "bold")).pack(anchor="w", pady=(0, 7))
        for label, command, color in [
            ("＋  Tambah Data", self.add_new, "#173B63"),
            ("▤  Data Penerima", self.show_data, "#168A83"),
            ("◈  Hitung MOORA", self.show_calculation, "#6576A8"),
            ("★  Hasil Ranking", self.show_ranking, "#C18A45"),
        ]:
            tk.Button(quick, text=label, command=command, bg=color, fg="#FFFFFF",
                      activebackground=color, activeforeground="#FFFFFF",
                      relief="flat", bd=0, cursor="hand2",
                      font=("Segoe UI", 9, "bold"), padx=14, pady=9
                      ).pack(side="left", padx=(0, 8))

        # Bagian bawah dashboard: tabel ranking dan ringkasan penerima teratas.
        lower = tk.Frame(self.content, bg="#F4F7FB")
        lower.pack(fill="both", expand=True)

        table_panel = tk.Frame(lower, bg="#FFFFFF", highlightthickness=1,
                               highlightbackground="#E2E8F0")
        table_panel.pack(side="left", fill="both", expand=True, padx=(0, 11))
        tk.Label(table_panel, text="PERINGKAT CALON PENERIMA",
                 bg="#FFFFFF", fg="#31465E",
                 font=("Segoe UI", 10, "bold")).pack(anchor="w", padx=14, pady=(12, 8))
        columns = ("rank", "nama", "nilai")
        tree = ttk.Treeview(table_panel, columns=columns, show="headings", height=6)
        for col, heading, width in [
            ("rank", "No.", 55), ("nama", "Nama Penerima", 250),
            ("nilai", "Nilai MOORA", 110)
        ]:
            tree.heading(col, text=heading)
            tree.column(col, width=width, anchor="w")
        tree.pack(fill="both", expand=True, padx=12, pady=(0, 12))
        for index, (record, score, _) in enumerate(ranked[:7], 1):
            tree.insert("", "end", values=(index, record["nama"], f"{score:.2f}"))
        if not ranked:
            tree.insert("", "end", values=("-", "Belum ada data penerima", "-"))

        side_panel = tk.Frame(lower, bg="#FFFFFF", width=265,
                              highlightthickness=1, highlightbackground="#E2E8F0")
        side_panel.pack(side="right", fill="y")
        side_panel.pack_propagate(False)
        tk.Label(side_panel, text="RINGKASAN PRIORITAS",
                 bg="#FFFFFF", fg="#31465E",
                 font=("Segoe UI", 10, "bold")).pack(anchor="w", padx=14, pady=(12, 12))
        tk.Label(side_panel, text="Prioritas tertinggi saat ini",
                 bg="#FFFFFF", fg="#8493A5",
                 font=("Segoe UI", 8)).pack(anchor="w", padx=14)
        tk.Label(side_panel, text=top_name, bg="#FFFFFF", fg="#173B63",
                 font=("Segoe UI", 12, "bold"), wraplength=225,
                 justify="left").pack(anchor="w", padx=14, pady=(4, 8))
        tk.Label(side_panel, text=f"Nilai MOORA: {highest}",
                 bg="#E7F3F3", fg="#117C78",
                 font=("Segoe UI", 10, "bold"), padx=10, pady=8
                 ).pack(fill="x", padx=14, pady=(0, 12))
        tk.Frame(side_panel, bg="#E4EAF1", height=1).pack(fill="x", padx=14, pady=4)
        tk.Label(side_panel, text="Catatan",
                 bg="#FFFFFF", fg="#31465E",
                 font=("Segoe UI", 9, "bold")).pack(anchor="w", padx=14, pady=(8, 4))
        tk.Label(side_panel,
                 text="Hasil ranking merupakan rekomendasi pendukung. Keputusan akhir tetap memerlukan verifikasi dan mengikuti ketentuan resmi.",
                 bg="#FFFFFF", fg="#73849A",
                 font=("Segoe UI", 8), wraplength=225,
                 justify="left").pack(anchor="w", padx=14)

    def show_data(self):
        self.clear_content("Data Penerima")
        top = tk.Frame(self.content, bg="#F4F7FB")
        top.pack(fill="x", pady=(0, 12))
        tk.Label(top, text="Daftar calon penerima bantuan sosial", bg="#F4F7FB",
                 fg="#8493A5", font=("Segoe UI", 9)).pack(side="left")
        tk.Button(top, text="＋ Tambah Data", command=self.add_new, bg="#173B63",
                  fg="white", activebackground="#102F50", relief="flat",
                  padx=16, pady=9, cursor="hand2", font=("Segoe UI", 9, "bold")).pack(side="right")
        searchrow = tk.Frame(self.content, bg="#F4F7FB")
        searchrow.pack(fill="x", pady=(0, 10))
        tk.Label(searchrow, text="Cari nama:", bg="#F4F7FB", fg="#52647A").pack(side="left")
        search = ttk.Entry(searchrow, width=32)
        search.pack(side="left", padx=8)
        cols = ("id", "nama", "umur", "pekerjaan", "pendapatan", "rumah", "tanggungan")
        tree = ttk.Treeview(self.content, columns=cols, show="headings")
        headers = [("id","ID",50),("nama","Nama",190),("umur","Umur",60),
                   ("pekerjaan","Pekerjaan",150),("pendapatan","Pendapatan",140),
                   ("rumah","Kondisi Rumah",140),("tanggungan","Tanggungan",100)]
        for c, h, w in headers:
            tree.heading(c, text=h); tree.column(c, width=w, anchor="w")
        tree.pack(fill="both", expand=True)
        def load(filter_text=""):
            for item in tree.get_children(): tree.delete(item)
            for r in self.get_records():
                if filter_text.lower() not in r["nama"].lower(): continue
                tree.insert("", "end", values=(r["id"], r["nama"], r["umur"], r["pekerjaan"],
                    f"Rp {r['pendapatan']:,}".replace(",", "."), r["rumah"], r["tanggungan"]))
        search.bind("<KeyRelease>", lambda e: load(search.get()))
        load()
        def open_selected_detail(_event=None):
            sel = tree.selection()
            if not sel:
                return
            rid = int(tree.item(sel[0], "values")[0])
            row = self.conn.execute("SELECT * FROM penerima WHERE id=?", (rid,)).fetchone()
            if not row:
                return
            r = dict(row)
            score, parts = calculate_moora([r], self.weights)[0][1:]
            detail = tk.Toplevel(self.root)
            detail.title("Detail Calon Penerima")
            detail.geometry("520x610")
            detail.configure(bg="#F4F7FB")
            detail.transient(self.root)
            tk.Label(detail, text=r["nama"], bg="#F4F7FB", fg="#1D3048",
                     font=("Segoe UI", 18, "bold")).pack(anchor="w", padx=22, pady=(20, 3))
            tk.Label(detail, text=r["alamat"], bg="#F4F7FB", fg="#8493A5",
                     font=("Segoe UI", 9)).pack(anchor="w", padx=22, pady=(0, 14))
            panel = tk.Frame(detail, bg="white", padx=18, pady=14,
                             highlightthickness=1, highlightbackground="#E2E8F0")
            panel.pack(fill="both", expand=True, padx=22, pady=(0, 16))
            details = [
                ("Umur", f'{r["umur"]} tahun'), ("Pekerjaan", r["pekerjaan"]),
                ("Pendapatan", f'Rp {r["pendapatan"]:,}'.replace(",", ".")),
                ("Status perkawinan", r["status"]), ("Kondisi rumah", r["rumah"]),
                ("Pendidikan", r["pendidikan"]), ("Disabilitas", r["disabilitas"]),
                ("Aset", r["aset"]), ("Jumlah tanggungan", str(r["tanggungan"])),
            ]
            for label, value in details:
                line = tk.Frame(panel, bg="white")
                line.pack(fill="x", pady=5)
                tk.Label(line, text=label, bg="white", fg="#8493A5",
                         font=("Segoe UI", 9), width=21, anchor="w").pack(side="left")
                tk.Label(line, text=value, bg="white", fg="#33445B",
                         font=("Segoe UI", 9, "bold"), anchor="w").pack(side="left")
            tk.Frame(panel, bg="#E9EEF5", height=1).pack(fill="x", pady=12)
            tk.Label(panel, text=f"Nilai MOORA (Yi): {score:.6f}",
                     bg="white", fg="#247D70",
                     font=("Segoe UI", 14, "bold")).pack(anchor="w")
            tk.Label(panel, text="Klik dua kali baris data untuk melihat detail.",
                     bg="white", fg="#9AA7A0", font=("Segoe UI", 8)).pack(anchor="w", pady=(8, 0))
        tree.bind("<Double-1>", open_selected_detail)
        actions = tk.Frame(self.content, bg="#F4F7FB")
        actions.pack(fill="x", pady=12)
        def selected():
            sel = tree.selection()
            if not sel:
                messagebox.showwarning("Pilih data", "Pilih salah satu data terlebih dahulu.")
                return None
            return int(tree.item(sel[0], "values")[0])
        def edit_selected():
            rid = selected()
            if rid is not None:
                self.open_form(rid)
        def delete_selected():
            rid = selected()
            if rid is not None:
                self.delete_record(rid)
        tk.Button(actions, text="Edit Data", command=edit_selected,
                  bg="#B98A48", fg="white", relief="flat", padx=18, pady=9).pack(side="left", padx=(0, 8))
        tk.Button(actions, text="Hapus Data", command=delete_selected,
                  bg="#C56F68", fg="white", relief="flat", padx=18, pady=9).pack(side="left")
        tk.Button(actions, text="Ekspor CSV", command=self.export_csv, bg="#168A83",
                  fg="white", relief="flat", padx=18, pady=9).pack(side="right")

    def add_new(self):
        self.open_form(None)

    def open_form(self, record_id=None):
        record = None
        if record_id is not None:
            row = self.conn.execute("SELECT * FROM penerima WHERE id=?", (record_id,)).fetchone()
            if not row: return
            record = dict(row)
        win = tk.Toplevel(self.root)
        win.title("Tambah Penerima" if record is None else "Edit Penerima")
        win.geometry("760x720")
        win.configure(bg="#F4F7FB")
        win.transient(self.root)
        win.grab_set()
        tk.Label(win, text="Form Data Calon Penerima", bg="#F4F7FB", fg="#1D3048",
                 font=("Segoe UI", 18, "bold")).pack(anchor="w", padx=24, pady=(20, 4))
        tk.Label(win, text="Isi data sesuai dokumen/verifikasi yang tersedia.",
                 bg="#F4F7FB", fg="#8493A5", font=("Segoe UI", 9)).pack(anchor="w", padx=24, pady=(0, 14))
        form = tk.Frame(win, bg="white", highlightthickness=1, highlightbackground="#E2E8F0")
        form.pack(fill="both", expand=True, padx=24, pady=(0, 18))
        fields = {}
        specs = [
            ("Nama Lengkap", "nama", "entry", None),
            ("Alamat", "alamat", "entry", None),
            ("Umur (tahun)", "umur", "entry", None),
            ("Pekerjaan", "pekerjaan", "combo", list(OPTIONS["Pekerjaan"])),
            ("Pendapatan per bulan (Rp)", "pendapatan", "entry", None),
            ("Status Perkawinan", "status", "combo", list(OPTIONS["Status Perkawinan"])),
            ("Kondisi Rumah", "rumah", "combo", list(OPTIONS["Kondisi Rumah"])),
            ("Pendidikan", "pendidikan", "combo", list(OPTIONS["Pendidikan"])),
            ("Disabilitas", "disabilitas", "combo", list(OPTIONS["Disabilitas"])),
            ("Aset", "aset", "combo", list(OPTIONS["Aset"])),
            ("Jumlah Tanggungan", "tanggungan", "entry", None),
        ]
        for i, (label, key, typ, opts) in enumerate(specs):
            row, col = divmod(i, 2)
            cell = tk.Frame(form, bg="white")
            cell.grid(row=row, column=col, sticky="ew", padx=18, pady=9)
            tk.Label(cell, text=label, bg="white", fg="#52647A",
                     font=("Segoe UI", 9, "bold")).pack(anchor="w", pady=(0, 5))
            if typ == "combo":
                widget = ttk.Combobox(cell, values=opts, state="readonly")
                widget.pack(fill="x")
            else:
                widget = ttk.Entry(cell)
                widget.pack(fill="x")
            fields[key] = widget
            if record:
                widget.set(str(record[key]))
        form.grid_columnconfigure(0, weight=1); form.grid_columnconfigure(1, weight=1)
        if record is None:
            defaults = {"umur":"35","pendapatan":"1000000","tanggungan":"1"}
            for k, v in defaults.items(): fields[k].insert(0, v)
            for k in ("pekerjaan","status","rumah","pendidikan","disabilitas","aset"):
                fields[k].current(0)

        def save():
            try:
                data = {
                    "nama": fields["nama"].get().strip(),
                    "alamat": fields["alamat"].get().strip(),
                    "umur": int(fields["umur"].get()),
                    "pekerjaan": fields["pekerjaan"].get(),
                    "pendapatan": int(fields["pendapatan"].get().replace(".", "").replace(",", "")),
                    "status": fields["status"].get(),
                    "rumah": fields["rumah"].get(),
                    "pendidikan": fields["pendidikan"].get(),
                    "disabilitas": fields["disabilitas"].get(),
                    "aset": fields["aset"].get(),
                    "tanggungan": int(fields["tanggungan"].get()),
                }
                if not data["nama"] or not data["alamat"]:
                    raise ValueError("Nama dan alamat wajib diisi.")
                if data["umur"] < 0 or data["umur"] > 120: raise ValueError("Umur harus 0–120 tahun.")
                if data["pendapatan"] < 0 or data["tanggungan"] < 0:
                    raise ValueError("Pendapatan dan tanggungan tidak boleh negatif.")
                if any(data[k] == "" for k in ("pekerjaan","status","rumah","pendidikan","disabilitas","aset")):
                    raise ValueError("Semua pilihan kriteria harus diisi.")
                if record_id is None:
                    keys = list(data.keys())
                    self.conn.execute(
                        f"INSERT INTO penerima ({','.join(keys)}, created_at) VALUES ({','.join(['?']*len(keys))}, ?)",
                        [data[k] for k in keys] + [datetime.now().isoformat(timespec="seconds")]
                    )
                else:
                    keys = list(data.keys())
                    self.conn.execute(
                        f"UPDATE penerima SET {','.join(k+'=?' for k in keys)} WHERE id=?",
                        [data[k] for k in keys] + [record_id]
                    )
                self.conn.commit()
                win.destroy()
                self.show_data()
                messagebox.showinfo("Berhasil", "Data penerima berhasil disimpan.")
            except ValueError as e:
                messagebox.showerror("Periksa input", str(e))
            except Exception as e:
                messagebox.showerror("Kesalahan", f"Gagal menyimpan data: {e}")

        tk.Button(win, text="Simpan Data", command=save, bg="#173B63", fg="white",
                  relief="flat", padx=24, pady=11, font=("Segoe UI", 9, "bold")).pack(pady=(0, 20))

    def delete_record(self, record_id):
        if record_id is None: return
        if messagebox.askyesno("Konfirmasi", "Yakin ingin menghapus data ini?"):
            self.conn.execute("DELETE FROM penerima WHERE id=?", (record_id,))
            self.conn.commit()
            self.show_data()

    def show_calculation(self):
        self.clear_content("Perhitungan MOORA")
        records = self.get_records()
        if not records:
            tk.Label(self.content, text="Belum ada data penerima. Tambahkan data terlebih dahulu.",
                     bg="#F4F7FB", fg="#8493A5", font=("Segoe UI", 11)).pack(anchor="w", pady=20)
            tk.Button(self.content, text="＋ Tambah Data", command=self.add_new, bg="#173B63",
                      fg="white", relief="flat", padx=18, pady=10).pack(anchor="w")
            return
        total = sum(self.weights.values())
        tk.Label(self.content, text="Model MOORA (Multi-Objective Optimization on the basis of Ratio Analysis)",
                 bg="#F4F7FB", fg="#1D3048", font=("Segoe UI", 12, "bold")).pack(anchor="w")
        tk.Label(self.content, text=f"Bobot saat ini berjumlah {total:g}; bobot dinormalisasi terhadap total bobot.",
                 bg="#F4F7FB", fg="#8493A5", font=("Segoe UI", 9)).pack(anchor="w", pady=(5, 12))
        box = tk.Frame(self.content, bg="white", padx=18, pady=14)
        box.pack(fill="x")
        tk.Label(box, text="Tahapan perhitungan:", bg="white", fg="#1D3048",
                 font=("Segoe UI", 10, "bold")).pack(anchor="w")
        steps = [
            "1. Membentuk matriks keputusan dari nilai setiap kriteria.",
            "2. Normalisasi menggunakan pembagi akar jumlah kuadrat setiap kolom kriteria.",
            "3. Mengalikan nilai normalisasi dengan bobot kriteria.",
            "4. Menghitung Yi = jumlah benefit terbobot − jumlah cost terbobot.",
            "5. Mengurutkan nilai Yi dari terbesar ke terkecil. Nilai terbesar menjadi peringkat pertama."
        ]
        for step in steps:
            tk.Label(box, text=step, bg="white", fg="#526274", font=("Segoe UI", 9),
                     justify="left", wraplength=1000).pack(anchor="w", pady=2)
        tk.Label(box, text="Benefit: Umur, Pekerjaan, Status Perkawinan, Kondisi Rumah, Pendidikan, Disabilitas, Aset, dan Jumlah Tanggungan.\nCost: Pendapatan bulanan (nilai rupiah asli).",
                 bg="white", fg="#173B63", font=("Segoe UI", 9, "bold"),
                 justify="left", wraplength=1000).pack(anchor="w", pady=(8, 2))
        tk.Button(self.content, text="Hitung Ulang MOORA", command=self.show_calculation,
                  bg="#168A83", fg="white", relief="flat", padx=18, pady=10).pack(anchor="w", pady=14)
        tk.Label(self.content, text="HASIL PERHITUNGAN TERKINI", bg="#F4F7FB",
                 fg="#33445B", font=("Segoe UI", 10, "bold")).pack(anchor="w", pady=(0, 8))
        tree = ttk.Treeview(self.content, columns=("nama", "benefit", "cost", "score"), show="headings", height=9)
        for c, h, w in [("nama", "Nama Penerima", 260), ("benefit", "Total Benefit", 150),
                        ("cost", "Total Cost", 150), ("score", "Nilai Yi / MOORA", 180)]:
            tree.heading(c, text=h); tree.column(c, width=w, anchor="w")
        tree.pack(fill="both", expand=True)
        for r, score, detail in self.get_ranked():
            tree.insert("", "end", values=(r["nama"], f"{detail['benefit']:.6f}",
                        f"{detail['cost']:.6f}", f"{score:.6f}"))

    def show_ranking(self):
        self.clear_content("Hasil Perangkingan")
        ranked = self.get_ranked()
        tk.Label(self.content, text="Peringkat diurutkan berdasarkan nilai optimasi MOORA (Yi) tertinggi ke terendah.",
                 bg="#F4F7FB", fg="#8493A5", font=("Segoe UI", 9)).pack(anchor="w", pady=(0, 12))
        tree = ttk.Treeview(self.content, columns=("rank", "nama", "score", "benefit", "cost", "status"), show="headings")
        for c, h, w in [("rank", "Peringkat", 85), ("nama", "Nama Penerima", 230),
                        ("score", "Nilai Yi", 130), ("benefit", "Benefit", 130),
                        ("cost", "Cost", 130), ("status", "Keterangan", 200)]:
            tree.heading(c, text=h); tree.column(c, width=w, anchor="w")
        tree.pack(fill="both", expand=True)
        for i, (r, score, detail) in enumerate(ranked, 1):
            tree.insert("", "end", values=(i, r["nama"], f"{score:.6f}",
                        f"{detail['benefit']:.6f}", f"{detail['cost']:.6f}",
                        "Prioritas ditinjau" if i <= max(1, round(len(ranked) * 0.3)) else "Perlu verifikasi"))
        tk.Label(self.content, text="Peringkat merupakan rekomendasi pendukung, bukan penetapan penerima. Verifikasi dan aturan resmi tetap diperlukan.",
                 bg="#F4F7FB", fg="#A87936", font=("Segoe UI", 9)).pack(anchor="w", pady=12)
        tk.Button(self.content, text="Ekspor Hasil CSV", command=self.export_ranking,
                  bg="#168A83", fg="white", relief="flat", padx=18, pady=10).pack(anchor="w")

    def show_settings(self):
        self.clear_content("Pengaturan Bobot")
        tk.Label(self.content, text="Atur bobot kepentingan setiap kriteria.", bg="#F4F7FB",
                 fg="#8493A5", font=("Segoe UI", 9)).pack(anchor="w", pady=(0, 12))
        panel = tk.Frame(self.content, bg="white", padx=20, pady=18)
        panel.pack(fill="x")
        vars_ = {}
        for i, (name, weight) in enumerate(self.weights.items()):
            row = tk.Frame(panel, bg="white")
            row.pack(fill="x", pady=6)
            tk.Label(row, text=name, bg="white", fg="#334155",
                     font=("Segoe UI", 9, "bold"), width=24, anchor="w").pack(side="left")
            v = tk.StringVar(value=str(weight))
            ttk.Entry(row, textvariable=v, width=12).pack(side="left")
            tk.Label(row, text="bobot", bg="white", fg="#9AA7A0").pack(side="left", padx=8)
            vars_[name] = v
        total_label = tk.Label(panel, text=f"Total bobot: {sum(self.weights.values())}",
                               bg="white", fg="#173B63", font=("Segoe UI", 10, "bold"))
        total_label.pack(anchor="w", pady=(12, 8))
        def update_total(*_):
            try: total_label.config(text=f"Total bobot: {sum(float(v.get()) for v in vars_.values()):g}")
            except ValueError: total_label.config(text="Total bobot: input belum valid")
        for v in vars_.values(): v.trace_add("write", update_total)
        def save_weights():
            try:
                new = {k: float(v.get()) for k, v in vars_.items()}
                if any(v < 0 for v in new.values()) or sum(new.values()) <= 0:
                    raise ValueError("Bobot tidak boleh negatif dan total harus lebih dari 0.")
                self.weights = new
                messagebox.showinfo("Berhasil", "Bobot berhasil diterapkan. Perhitungan akan menggunakan bobot baru.")
                self.show_settings()
            except ValueError as e: messagebox.showerror("Bobot tidak valid", str(e))
        tk.Button(self.content, text="Simpan Bobot", command=save_weights,
                  bg="#173B63", fg="white", relief="flat", padx=20, pady=10).pack(anchor="w", pady=14)
        tk.Label(self.content, text="Bobot awal hanya contoh. Pastikan total dan prioritas bobot disepakati serta didokumentasikan.",
                 bg="#F4F7FB", fg="#A87936", font=("Segoe UI", 9)).pack(anchor="w")

    def export_csv(self):
        records = self.get_records()
        if not records:
            messagebox.showinfo("Ekspor", "Belum ada data untuk diekspor."); return
        path = filedialog.asksaveasfilename(defaultextension=".csv",
                    filetypes=[("CSV files", "*.csv")], initialfile="data_penerima_bansos.csv")
        if not path: return
        with open(path, "w", newline="", encoding="utf-8-sig") as f:
            writer = csv.DictWriter(f, fieldnames=list(records[0].keys()))
            writer.writeheader(); writer.writerows(records)
        messagebox.showinfo("Berhasil", f"Data berhasil diekspor ke:\n{path}")

    def export_ranking(self):
        ranked = self.get_ranked()
        if not ranked:
            messagebox.showinfo("Ekspor", "Belum ada hasil perhitungan."); return
        path = filedialog.asksaveasfilename(defaultextension=".csv",
                    filetypes=[("CSV files", "*.csv")], initialfile="hasil_ranking_moora.csv")
        if not path: return
        with open(path, "w", newline="", encoding="utf-8-sig") as f:
            writer = csv.writer(f)
            writer.writerow(["Peringkat", "Nama", "Nilai Yi MOORA", "Total Benefit", "Total Cost", "Umur", "Pekerjaan", "Pendapatan",
                             "Status Perkawinan", "Kondisi Rumah", "Pendidikan", "Disabilitas", "Aset", "Tanggungan"])
            for i, (r, score, detail) in enumerate(ranked, 1):
                writer.writerow([i, r["nama"], score, detail["benefit"], detail["cost"], r["umur"], r["pekerjaan"], r["pendapatan"],
                    r["status"], r["rumah"], r["pendidikan"], r["disabilitas"], r["aset"], r["tanggungan"]])
        messagebox.showinfo("Berhasil", f"Hasil ranking berhasil diekspor ke:\n{path}")

    def on_close(self):
        self.conn.close()
        self.root.destroy()

if __name__ == "__main__":
    root = tk.Tk()
    app = BansosApp(root)
    root.protocol("WM_DELETE_WINDOW", app.on_close)
    root.mainloop()
