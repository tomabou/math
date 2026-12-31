import Rank2.Internal.PreparePlan

/-! Both ledgers at the origin. Scalar endpoints on the ledgers
are unused and set to zero. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Star.Board
open Pencil Transfer Surface
open Bridge (Twin Side)

abbrev MatrixW (m : ℕ) := Mat (Line m) (Line m)

variable {m d w h b j L : ℕ} {K : Type} [Field K] [DecidableEq K] {g : Gauge K}
    {D : Wire} {X : D K} {A C : Mid m K} {z : Fin d → K} {c : Fin m → K}
    {k : Fin m} {P : Code D (MatrixW m)} {T : Ticket m}

def origin (m : ℕ) : Code D (Point m) := .tab (fun _ => .lit false)

theorem origin_ok (g : Gauge K) (X : D K) (m : ℕ) :
    Cost g (origin m) X (0 : Fin m → K) (m*3) 2 := by
  have he := Cost.table (p := fun _ : Fin m => (Code.lit false : Code D _))
    (v := (0 : Fin m → K)) (fun _ => Cost.lit g X false)
  rw [Fintype.card_fin] at he; exact he

def screen (P : Code D (MatrixW m)) : Code D (Face m) :=
  .matrix fun i j => match i,j with
    | some p,some q => .get P p q
    | _,_ => .lit false

def openBook (L : ℕ) (P : Code D (MatrixW m)) : Code D (Side m L) :=
  .pair (origin m) (Book.startup L (screen P))

def start (L : ℕ) (A C : Mid m K) : Twin m L K :=
  ⟨0,0,Book.blank (shape 0 0 C 0) L,Book.blank (shape 0 0 A 0) L⟩

def openW (m L : ℕ) := m*3+(Dense.area m 4 + L*(Book.zeroW m+2))

theorem screen_ok (hp : Cost g P X C 0 h) (hh : 2 ≤ h) :
    Cost g (screen P) X (shape 0 0 C 0) (Dense.area m 4) h := by
  rw [← Dense.area_eq]
  apply Cost.matrix
  rintro (_|p) (_|q)
  · exact (Cost.lit g X false).weaken (by decide) hh
  · exact (Cost.lit g X false).weaken (by decide) hh
  · exact (Cost.lit g X false).weaken (by decide) hh
  · exact hp.cell p q

theorem open_ok (hp : Cost g P X C 0 h) (hh : 2 ≤ h) (L : ℕ) :
    Cost g (openBook L P) X ((0 : Fin m → K),(Book.blank (shape 0 0 C 0) L).pack)
      (openW m L) h :=
  ((origin_ok g X m).pair (Book.startup_ok (screen_ok hp hh) L)).weaken le_rfl (by omega)

omit [DecidableEq K] in
theorem resolves_zero (A : Mid m K) : Resolves A (scales (0 : Fin m → K)) 0 := by
  rw [Bridge.scale_zero]; exact Transfer.zero A

omit [DecidableEq K] in
theorem advance_zero (A : Mid m K) : advance A 0 = A := by simp [advance]

omit [DecidableEq K] in
theorem amp_zero (c : Fin m → K) : amp 0 c = 0 := by funext i; simp [amp]

omit [DecidableEq K] in
theorem start_records (hl : Limits g b h j A C c k) (L : ℕ) :
    Records g b h j A C c k (start L A C) 0 0 := by
  have hb := hl.bounds
  have hj := hl.top.diff
  have hz : Stage.Bounded g h (0 : Fin m → K) := fun _ =>
    (Fits.zero (b := 0) (d := 1) g one_ne_zero (ValidScale.one _)).height_le.trans (by omega)
  have low {B : Mid m K} (hh : Bridge.Limit g b h j 0 B 0) :
      Low g (Book.factorH j) (Ledger m L) (Book.blank (shape 0 0 B 0) L).pack := by
    have ht := hh.point hz (resolves_zero B)
    rw [point_zero] at ht
    exact (Book.low_blank ht (by omega) L).mono (le_max_left ..)
  refine ⟨hl,resolves_zero A,resolves_zero C,(amp_zero c).symm,?_,?_,hz,hz,low hl.raw,low hl.top⟩
  · rw [point_zero]; exact Book.blank_flat ..
  · rw [point_zero]; exact Book.blank_flat ..

omit [DecidableEq K] in
theorem start_good (hl : Limits g b h j A C c k) (hz : Stage.Alphabet g b z) (hh : Hub A k)
    (hd : Draft (face A k) (leaves k) T.sites) (ht : T.Valid (face A k) (leaves k))
    (L : ℕ) :
    Good g b h j z k c (face A k) T (Panel.roots T) (fun _ => 0) A C (start L A C) 0 0 := by
  refine ⟨start_records hl L,hz,?_,?_⟩
  · rw [advance_zero]; exact fun _ hi => hh.live hi
  · rw [advance_zero]; exact Pace.begin hd ht

end Rank2.Internal.Star.Board
