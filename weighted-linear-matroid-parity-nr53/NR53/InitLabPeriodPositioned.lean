import NR53.InitLabPeriodCreatedAll
import NR53.InitLabPeriodOrigins

/-! The original piles serve as a linear size reference across the period, including branches now hidden. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Finset Front Phys Skew Skew.Hubs Wedge Phys.Reader Wedge.Recover
open scoped Classical
variable {F G U : Type} [Field F] [DecidableEq F] {n m H d t N : ℕ}
  {i j a k : Fin n} {L K : Set (Fin n)} {s p π r : Fin n → ℤ}
  {u g z z' : Fin n → Pile F} {B : Plate F n} {P : FamilyOut F (Fin n)}
  {γ : Fin n → Bool} {root : Fin n → Fin n} {c : Stock F} {t₁ : Palette n m}
  {A : Tagged F (Fin n) (Fin m)} {α : Fin n → Fin m → Prop}
  {μ ρ : Fin n → ℕ} {σ τ : Fin n → Set (Fin n) → Prop}
  {x y : Cabinet F}
variable [Fintype U] {D₀ : Family F (Fin n) U} {R : Hubs D₀ G}
  {S : Set G} {pieces : G → FamilyOut F (Fin n)}
variable {π' : Fin n → ℤ} {M : Set (Fin n)}
open Ordinary Recovery.Extract Substitute.Pool
variable {r₀ : ℕ} {q : Selection r₀} {ℓ : Layout m q n} {b : Addr}
  {u₀ : Mem ℕ} {y₀ : Tableau F} {D : ℕ}
open Packing Tables Phys.Bands.Level Matrix
variable {l : IndexStack F} {a₀ : Tables} {C : Matrix (Fin n) (Fin n) F}
  {f : Fin n → Prop} {I : Type*} {T₀ : I → ℝ}

theorem Stock.prior_at_entry
    (count : Phys.Reader.Collect.mass n (Phys.Roll.layer x) ≤ 120*N)
    (depth : ∀ i : Fin n, (x.2 i.val).2.1 ≤ 200*(N+1)^2)
    (D H r₀ d m : ℕ) (b : Addr) (l : IndexStack F) :
    let v := tables n r₀ D H x
    Prior n N (Stock.create n m d x v b l) x (trimmed n v x) := by
  intro v
  have level (i : Fin n) := congrFun
    (Stock.create_levels (x:=x) (b:=b) (l:=l) (D:=D) (r₀:=r₀) (m:=m)
      (n:=n) (H:=H) (d:=d)) i
  refine ⟨count,depth,?_,?_,?_⟩
  · intro i h
    rw [Stock.create_virtual] at h
    change (Stock.create n m d x v b l).levels n i ≤ 1
    rw [level,newMark,ite_eq_left h]
  · intro i h
    rw [Stock.create_virtual] at h
    change (Stock.create n m d x v b l).levels n i ≤ _
    rw [level,newMark,ite_eq_right h,firstMark,Period.mark]
    exact Nat.sub_le _ _
  intro i h k _
  rw [Stock.create_virtual] at h
  rw [trimmed_at,rebuilt,ite_eq_right h]

/-! Combine the physical identity table, guard, archived data and size reference used at every upper query. -/
section
variable {old : Cabinet F} {z₀ : Depot F} {stepCount : ℕ}

structure Positioned (c : Stock F) (b : Addr) (α : Fin n → Fin m → Prop)
    (D d H t N : ℕ) (ρ : Fin n → ℕ) (old x : Cabinet F) : Prop where
  labels : c.LabelsAt (Stock.columns n x) m d
  partition : Partitioned c α (Stock.columns n x) (Front.paint n x.1.1) H x
  clock : Locked D t (c.levels n) ρ x
  order : Bands.Ordered n x
  sums : ∀ i : Fin n, Pile.Sums i.val (piles n x i)
  ids : c.indexOf = Mark.reverseIndex b m
  prior : Prior n N c old x

theorem Verified.position (q₁ : Verified x C root s)
    (r : r₀ = x.1.1.1.1.1.2) (size : r₀ ≤ n)
    (color : Front.paint n x.1.1 = s) (w : IndexStack.Kept α x f l)
    (dead : ∀ i : Fin n, f i → Bands.Level.depth x i.val = 0)
    (sums : ∀ i : Fin n, Pile.Sums i.val (x.2 i.val))
    (count : Phys.Reader.Collect.mass n (Phys.Roll.layer x) ≤ 120*N)
    (depth : ∀ i : Fin n, (x.2 i.val).2.1 ≤ 200*(N+1)^2)
    (h : 0 < H) (D d : ℕ) (b : Addr) {B₀ : ℕ} (limit : 4*H ≤ B₀) :
    let v := tables n r₀ D H x
    let y := trimmed n v x
    Positioned (Stock.create n m d x v b l) b α D d B₀ 0 N (firstLabel n D x) x y := by
  obtain ⟨clock,labels,ord⟩ := q₁.locked_labels size D d H m b l
  have p := q₁.partitioned r size color w dead h D d b limit
  rw [← color] at p
  exact ⟨labels,p,clock,ord,trimmed_sums sums _,rfl,
    Stock.prior_at_entry count depth D H r₀ d m b l⟩

end

end NR53.Branched.Rescan.Period
