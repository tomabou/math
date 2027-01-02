import NR15.Handoff.State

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


open NR53.Contacts.Remap.Trail
variable {s : Bool}

def pull (s : Bool) (r : Ids) (u : ℕ) (A : Grid F) : Grid F :=
  rectangle u r.1 fun i k => peek s A (r.2 k) i

def write (s : Bool) (r : Ids) (u : ℕ) (A V : Grid F) : Grid F :=
  scatter s r u (fun k i => A i k) V

theorem get (u₀ : i₀ < u) (e : k < r.1) :
    pull s r u A i₀ k = peek s A (r.2 k) i₀ := rectangle_in _ u₀ e

theorem active (w : NR53.Lists f b r) (u₀ : i₀ < u) (e : k < r.1) :
    peek s (write s r u A V) (r.2 k) i₀ = A i₀ k :=
  moved_cell (V₀:=fun k i => A i k) w e u₀

theorem passive (w : NR53.Lists f b r) (u₀ : f j₀ ≠ true) :
    peek s (write s r u A V) j₀ i₀ = peek s V j₀ i₀ :=
  static_cell (V₀:=fun k i => A i k) w u₀

abbrev Source (F : Type) := (Ids × ℕ) × Grid F

theorem pay_pull (s : Bool) (v : ι → Source F) (b₀ : Budget T)
    (q : ∀ i, ((v i).1.2:ℝ) ≤ T i ∧ ((v i).1.1.1:ℝ) ≤ T i ∧
      ((v i).1.2:ℝ)*(v i).1.1.1 ≤ T i) :
    Paid F v (fun i => pull s (v i).1.1 (v i).1.2 (v i).2) T := by
  have x := Fixed.var (F:=F) (X:=Source F)
  have y := Fixed.var (F:=F) (X:=(Source F × ℕ) × ℕ)
  let u := y.fst.fst.snd
  let i := y.fst.snd
  let j := y.fst.fst.fst.fst.snd.get y.snd
  exact x.fst.snd.payRect x.fst.fst.fst
    ((Fixed.bit s).branch ((u.get i).get j) ((u.get j).get i)) v b₀ q

theorem pay_write (s : Bool) (v : ι → Parcel (Grid F) F) (b₀ : Budget T)
    (q : ∀ i, ((v i).1.2:ℝ)*(v i).1.1.1 ≤ T i) :
    Paid F v (fun i => write s (v i).1.1 (v i).1.2 (v i).2.2 (v i).2.1) T := by
  have x := Fixed.var (F:=F) (X:=(Grid F × ℕ) × ℕ)
  exact paid_scatter s v ((x.fst.fst.get x.snd).get x.fst.snd) b₀
    fun i => by rw [mul_comm]; exact q i


end NR15.Handoff
