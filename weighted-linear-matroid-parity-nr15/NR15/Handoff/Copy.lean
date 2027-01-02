import NR15.Handoff.Bridge

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Handoff

open NR53 Matrix Finset NR53.Wedge NR53.Phys NR53.Front NR53.Repair
open NR15.Ridge NR15.Volume NR15.Journal
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n d t H N h J u l b k j₀ i₀ : ℕ}
 {i j a : Fin n} {S C U : Set (Fin n)} {g g' : Fin n → Fin n}
 {G K : Matrix (Fin n) (Fin n) F} {x y : Fin n → F} {γ : Fin n → Bool}
 {A B V W : Grid F} {p : Mouth.Scale} {z z' : Cabinet F} {f : Mem Bool} {r : Ids}
 {ι : Type*} {T : ι → ℝ} {δ : ℝ}

variable {χ : Fin n → Bool} {X : List (Fin n)} {κ : Spin.Archive F (Fin n)} {c : Deck F n}
  {σ : Fin n → ℤ} {L L' : List (Stroke F n)} {m₀ : Mem ℕ} {v : ℝ}

variable {Y : ℕ → Fin n → F} {Q b₀ : ℕ}
variable {s : Call F}


open NR53.Contacts.Remap.Trail

def copy (f : Mem Bool) (b n : ℕ) (A V : Grid F) : Grid F :=
  let r := ids f b
  scatter true r n (fun k i => A (r.2 k) i) V

theorem copy_in (k : f j₀) (l : j₀ < b) (e : i₀ < n) :
    copy f b n A V i₀ j₀ = A j₀ i₀ := by
  let r := ids f b
  obtain ⟨t,o,h⟩ := (ids_spec f b).all _ l k
  have w := moved_cell (S:=true) (V₀:=fun t i => A (r.2 t) i) (W:=V) (ids_spec f b) o e
  change copy f b n A V i₀ (r.2 t) = A (r.2 t) i₀ at w
  change r.2 t = j₀ at h
  rwa [h] at w

theorem copy_out (k : f j₀ ≠ true) : copy f b n A V i₀ j₀ = V i₀ j₀ :=
  static_cell (S:=true) (V₀:=fun t i => A ((ids f b).2 t) i) (ids_spec f b) k

abbrev Copy (F : Type) := (Mem Bool × ℕ × ℕ) × Grid F × Grid F

theorem pay_copy (a₀ : ι → Copy F) (h₀ : Budget T)
    (w : ∀ i, ((a₀ i).1.2.1:ℝ) ≤ T i)
    (r₀ : ∀ i, ((a₀ i).1.2.2:ℝ) * (ids (a₀ i).1.1 (a₀ i).1.2.1).1 ≤ T i) :
    Paid F a₀ (fun i => copy (a₀ i).1.1 (a₀ i).1.2.1 (a₀ i).1.2.2 (a₀ i).2.1 (a₀ i).2.2) T := by
  have x := Paid.input (F:=F) (a:=a₀) (T:=T)
  have r := (x.fst.fst.pair x.fst.snd.fst).seq (pay_ids _ h₀ w)
  have y := Fixed.var (F:=F) (X:=((Ids × Grid F) × ℕ) × ℕ)
  exact ((r.pair x.fst.snd.snd).pair (x.snd.snd.pair (r.pair x.snd.fst))).seq
    (paid_scatter true _ ((y.fst.fst.snd.get (y.fst.fst.fst.snd.get y.fst.snd)).get y.snd)
      h₀ fun i => by rw [mul_comm]; exact r₀ i)


end NR15.Handoff
