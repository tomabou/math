import NR53.TieLabGlueInterval

/-! Each old or new record touches only the axes of its old top component. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Forest.Review
open Finset Matrix Module Skew Front Wedge Wedge.Spin Phys Classical
open Phys.Reader Branched Branched.Refill Postorder Postorder.Split Contacts.Remap Observed
variable {F : Type} [Field F] [DecidableEq F] {n m c l k o d i j a b : ℕ}
  {ι : Type*} {T : ι → ℝ} {Q : ι → ℕ}
  {y : Refill.File F} {vr : Fast.Ranges} {labels : Mem ℕ} {fees : Mem ℤ}
  {e : Fin m ↪ Fin n} {κ : Replace.Packet F}
variable {α β γ ω : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ}
  {Y : FamilyOut F (Fin n)} {A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r₀ : Bool} {x z : Fin n} {heads : Mem ℕ} {lit : Mem Bool}
variable [NeZero n]
variable {v : Addresses} {w : Mem Bool} {g : Flip.Board F} {side : Fin n → Bool}
  {J : Matrix (Fin n) (Fin n) F}
variable [NeZero m] {r p h : ℕ} {S : Selection r} {V U : Selection p} {book : Layout p S n}
  {τ : Reprice.Task (↥V) m} {w' : Fin p → ℤ} {L : Prices r h} {init : Fin n → ℤ}
  {mates : Mem ℕ}
open Gauge Wedge.Spin.Crop Phys.Uncut Phys.Uncut.Timeline.Track
variable {issuer : Issuer F} {δ : ℝ} {solver : Sparse.Input F → Sparse.Stage F}
  {result : Sparse.Stage F}
variable {D : Data F}
open Branched.Rescan.Renew

section

def nextPage (n : ℕ) (solver : Sparse.Input F → Sparse.Stage F) (D : Data F) :=
  emptyPage n 0 (fun _ => 0) (output solver D).2.1 (output solver D).1.1

namespace Prepared
variable (t : Prepared D book α J side)
include t

theorem old_part (u : Root α 0 γ b) :
    Glue.Covered D.file n b γ.nodes γ.zone := by
  obtain ⟨_,_,_,h,_⟩ := t.kept
  obtain ⟨_,_,z⟩ := u.tape h
  apply Glue.covered z
  rw [t.size]
  simpa using u.limits.2

theorem new_part (issuer : Issuer F) (g : Solves solver) (u : Root α 0 γ b)
    (h : k < offsetSize (shift solver D) b γ) :
    ∀ i, Selected (nextPage n solver D) n (shift solver D b+k) i → i ∈ γ.zone := by
  by_cases z : γ.nodes = 0
  · simp [offsetSize,z] at h
  have w := t.partitioned issuer g _ _ u
  rw [Ticket,ite_eq_right z] at w
  rcases w with ⟨_,c,v⟩|⟨_,_,_,_,_,_,_,a,_,_,s,l⟩
  · intro i p
    rw [v] at h
    exact (t.old_part u).inside k h i (((c k h).area i).mp p)
  intro i p
  rw [a.size]
  exact s.tape.internal k (h.trans_eq l.symm) i p

end Prepared

end

/-! Before each root starts, all its fees and relative order are unchanged in both archives. -/
namespace Prepared
variable (t : Prepared D book α J side)

include t

theorem old_unused (u : Root α 0 γ b) (i : Fin n) (p : i ∈ γ.zone) :
    Glue.unused D.file i b := by
  intro k h z
  have e : k < 0+α.nodes := h.trans_le ((Nat.le_add_right _ _).trans u.limits.2)
  obtain ⟨ω,d,v,a,w⟩ := root_at (Nat.zero_le k) e
  obtain ⟨m,g,y⟩ := Glue.root_number (f:=id) (γ:=ω) (b:=d) a w
  have r : m < ω.nodes := by simpa [offsetSize] using g
  rw [y] at z
  have q := (t.old_part v).inside m r i z
  have j := (u.unique_axis t.tagged.apart v p q).2
  exact h.not_ge (j.trans_le a)

theorem new_unused (issuer : Issuer F) (g : Solves solver) (u : Root α 0 γ b)
    (i : Fin n) (p : i ∈ γ.zone) :
    Glue.unused (nextPage n solver D) i (shift solver D b) := by
  intro k h z
  have v := t.maps (solver:=solver)
  have e : k < shift solver D (0+α.nodes) :=
    h.trans_le (v.1 ((Nat.le_add_right _ _).trans u.limits.2))
  obtain ⟨ω,d,r,_,y,w⟩ := Glue.root_at_image (v.2.1.trans_le (Nat.zero_le k)) e
  obtain ⟨m,a,l⟩ := Glue.root_number y w
  rw [l] at z
  have q := t.new_part issuer g r a i z
  rw [← (u.unique_axis t.tagged.apart r p q).2] at y
  exact h.not_ge y

end Prepared

/-! The small solver retains the exact tie comparisons made by its own final retie. -/
theorem ordered_result {X : Type} [Fintype X] {τ : Reprice.Task X m}
    {η : Spin.Structure (Fin m)} {p' π' : Fin m → ℤ}
    {K C : Matrix (Fin m) (Fin m) F} {M : (Fin m → F) →ₗ[F] (Fin m → F)}
    (v : Sparse.ValidOutput τ y η p' π' K C M result) :
    Restitch.Ordering (page result) m (Glue.order (page result) m) := by
  obtain ⟨κ,π₀,q,G,w,op,h,z,t,rfl⟩ := v.realizes
  obtain ⟨γ,D,R,_,_,_,_,_,_,played,_⟩ := h.pending
  exact Glue.ordered played (fun i _ => pad_axis _ _ i)

theorem Focus.ordered (f : Focus D book α J side j γ b (D.ids j) e)
    (issuer : Issuer F) (g : Solves solver) :
    let p := page (solver (localInput D j))
    Restitch.Ordering p m (Glue.order p m) := by
  obtain ⟨_,_,q,t⟩ := f.task
  obtain ⟨_,_,_,h,u⟩ := f.ready.kept
  obtain ⟨_,_,d,r⟩ := f.root.kept h u
  obtain ⟨_,_,_,_,z⟩ := (f.input q t).result issuer g q f.full f.count
    (f.root.close f.ready.layout.closed) r d (Branched.sign_odd _)
  exact ordered_result z

/-! Read the two witness forms for a copied or regenerated complete component. -/
theorem Focus.order_copy (f : Focus D book α J side j γ b (D.ids j) e)
    (issuer : Issuer F) (g : Solves solver) (s : D.cap < (D.ids j).1.2)
    (u : Restitch.Ordering D.file n (Glue.order D.file n))
    (p : k < offsetSize (shift solver D) b γ) :
    let y := nextPage n solver D
    Glue.tests y n (Glue.order y n) (shift solver D b+k) := by
  have z := f.cover (solver:=solver)
  rw [f.large s] at z
  rw [f.length,f.large s,f.copied.2] at p
  refine Glue.copied (y:=nextPage n solver D) (f.ready.old_part f.root)
    (z.copy f.copied.1) ?_ u ?_ p
  · rw [← f.copied.2]
    exact z.room
  intro i w
  obtain ⟨t,r,_⟩ := f.idle issuer g s i w
  exact ⟨f.ready.old_unused f.root i w,f.ready.new_unused issuer g f.root i w,r.trans t.symm⟩

theorem Focus.stored (f : Focus D book α J side j γ b (D.ids j) e)
    (issuer : Issuer F) (g : Solves solver) (s : (D.ids j).1.2 ≤ D.cap) :
    let y := solver (localInput D j)
    Saved e y (fun i => (output solver D).2.1 i.val) (output solver D).1.1
      (shift solver D b) (output solver D).2.2 ∧
      offsetSize (shift solver D) b γ = (page y).count := by
  have h := (f.trace issuer g).2
  have z := f.cover (solver:=solver)
  have y := f.length (solver:=solver)
  rw [f.solve s] at z y
  exact ⟨h.saved f.order z (fun i => f.read issuer g s _ (active e f.full.size i)),
    y.trans (h.length (n:=n) (v:=D.ids j) (w:=D.mark j))⟩

/-! The physical splice obeys the full stable tie-breaking order on every record. -/
theorem Focus.order_local (f : Focus D book α J side j γ b (D.ids j) e)
    (issuer : Issuer F) (g : Solves solver) (s : (D.ids j).1.2 ≤ D.cap)
    (u : Glue.RowFirst n D.lit) (p : k < offsetSize (shift solver D) b γ) :
    let y := nextPage n solver D
    Glue.tests y n (Glue.order y n) (shift solver D b+k) := by
  obtain ⟨r,h⟩ := f.stored issuer g s
  have m : StrictMono e := Glue.ranked_order u D.width f.ready.width f.order
  refine Glue.pushed (x:=page (solver (localInput D j))) (y:=nextPage n solver D)
    r.tape (f.trace issuer g).2.pins m (f.ordered issuer g) ?_ (p.trans_eq h)
  intro i
  exact ⟨f.ready.new_unused issuer g f.root _ (active e f.full.size i),(r.prices i).symm⟩

theorem Prepared.ordered (t : Prepared D book α J side) (issuer : Issuer F)
    (g : Solves solver) (u : Glue.RowFirst n D.lit)
    (v : Restitch.Ordering D.file n (Glue.order D.file n)) :
    let y := nextPage n solver D
    Restitch.Ordering y n (Glue.order y n) := by
  apply (Glue.default_rank _ _).finish
  intro k h
  have m := t.maps (solver:=solver)
  have w : k < shift solver D (0+α.nodes) := by
    rw [Nat.zero_add,← t.size,m.2.2]
    exact h
  obtain ⟨γ,b,r,z,a,l⟩ := Glue.root_at_image (m.2.1.trans_le (Nat.zero_le k)) w
  obtain ⟨j,e,f⟩ := t.at_root r z
  let : NeZero (D.ids j).1.1 := ⟨f.nonempty.ne'⟩
  obtain ⟨c,p,rfl⟩ := Glue.root_number a l
  rcases lt_or_ge D.cap (D.ids j).1.2 with d|d
  · exact f.order_copy issuer g d v p
  exact f.order_local issuer g d u p

end NR53.Repair.Actual.Forest.Review
