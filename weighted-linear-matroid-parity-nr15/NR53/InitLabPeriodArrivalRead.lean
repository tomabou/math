import NR53.InitLabPeriodTurnData
import NR53.KiteMachine
import NR53.OldGates
import NR53.PortPair

/-! Enumerate the two removed unit axes as a pair in either direction, without choosing an ordering for the test. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Matrix Finset Module Skew Skew.Hubs Front Phys Wedge Wedge.Recover Wedge.Spin
open Spin.Deferred Spin.Deferred.Ledger UpperFile
open Ordinary Recovery.Extract Substitute.Pool Rack NR53.Interval
open scoped Classical
variable {F G U : Type} [Field F] [DecidableEq F] {n m d h k rank H N w : ℕ} {δ : ℝ}
  {root : Fin n → Fin n} {V₀ : Type} [Fintype V₀] [DecidableEq V₀]
  {A : Mat F d m} {cost : Fin m → ℤ} {J : Selection m} {L : Prices d h}
  {g : Fin n → Prop} {q : Fin n → Fin n}
  {ρ : Fin n → ℕ} {prior : Cabinet F}
  {n₀ κ : ℕ}
  [Fintype U] [Fintype G] {D : Family F (Fin n) U} {R : Hubs D G}
open Phys.Reader Restitch Restart
variable {l : Answer} {opt : ℕ × ℕ × Bool} {b : Addr} {s : Slim.Start F} {c : Stock F}
  {z : Depot F} {board : Tableau F} {span tick t : ℕ} {f : Mem ℕ}
  {τ : Reprice.Task (Ordinary.Name m (chosen d l.2)) n}
  {e : ↥(chosen d l.2) → Fin n} {pieces : G → FamilyOut F (Fin n)}
  {L' : Prices d h} {J₁ : Selection m} {ι : Fin n ↪ Fin n₀}
  {i : Fin n} {y : Cabinet F}
namespace Bound
variable {S T : Selection d} {u : ↥S → Fin n} {j : Fin n}

theorem removed_two (i j : ↥S) (a : S \ T = {i.val,j.val}) :
    removed u T = {u i,u j} := by
  ext k
  rw [removed_iff,mem_insert,mem_singleton]
  constructor
  · rintro ⟨l,h,rfl⟩
    have p : l.val ∈ S \ T := mem_sdiff.mpr ⟨l.property,h⟩
    rw [a,mem_insert,mem_singleton] at p
    exact p.imp (fun e => congrArg u (Subtype.ext e)) (fun e => congrArg u (Subtype.ext e))
  rintro (rfl|rfl)
  · exact ⟨i,(mem_sdiff.mp (show i.val ∈ S \ T by rw [a]; simp)).2,rfl⟩
  exact ⟨j,(mem_sdiff.mp (show j.val ∈ S \ T by rw [a]; simp)).2,rfl⟩

theorem removal_exists (u : ↥S → Fin n) {i j : ↥S} (ne : u i ≠ u j) :
    ∃ T ⊆ S, (S \ T).card = 2 ∧ removed u T = {u i,u j} := by
  have h : i.val ≠ j.val := fun e => ne (congrArg u (Subtype.ext e))
  let T := S \ {i.val,j.val}
  have a : S \ T = {i.val,j.val} := by
    ext k
    simp only [T,mem_sdiff,mem_insert,mem_singleton]
    have := i.property
    have := j.property
    grind
  exact ⟨T,sdiff_subset,by simp [a,h],removed_two i j a⟩

theorem removal_read (u : ↥S → Fin n) (f : Function.Injective u)
    (a : (S \ T).card = 2) :
    ∃ i j : ↥S, u i ≠ u j ∧ removed u T = {u i,u j} := by
  obtain ⟨i,j,ne,p⟩ := card_eq_two.mp a
  let a₀ : ↥S := ⟨i,(mem_sdiff.mp (show i ∈ S \ T by rw [p]; simp)).1⟩
  let b₀ : ↥S := ⟨j,(mem_sdiff.mp (show j ∈ S \ T by rw [p]; simp)).1⟩
  exact ⟨a₀,b₀,fun e => ne (congrArg Subtype.val (f e)),removed_two a₀ b₀ p⟩

/-! At a zero clock, the equality graph scan detects a pair of gates of zero total fee. -/
def arrival (x : Cabinet F) := Front.anyGate (litData x.1.1)

theorem arrival_ports (p : Portals R y pieces g q) (t : y.1.1.2.1 = 0) :
    arrival y = true ↔ ∃ i, g i ∧ Front.fees R pieces (axis F i) 0 := by
  rw [arrival,Front.any_iff p.stack.root.lit]
  apply exists_congr
  intro i
  have e : eqRow D y.1.1 i ≠ 0 ↔ g i := by
    rw [p.row]
    exact ⟨fun w => by by_contra a; exact w (p.gates.offGate _ a),p.nonzero⟩
  rw [show (0:ℤ) = -2*y.1.1.2.1 by rw [t,mul_zero]]
  exact ⟨fun ⟨a,v⟩ => ⟨e.mp a,(p.exact (e.mp a)).mp v⟩,
    fun ⟨a,v⟩ => ⟨e.mpr a,(p.exact a).mpr v⟩⟩

theorem priced_pair (p : Portals R y pieces g q)
    (a : Auxiliary R pieces g q (evalAt n y.1.1.1.2) (Front.paint n y.1.1))
    (t : y.1.1.2.1 = 0) (i j : Fin n) (h : g i) (k : g j) (v : i ≠ j) :
    (∃ w, payable pieces (others R g) (matrixForm D.form) {q i,q j} w ∧
      0 = duty (evalAt n y.1.1.1.2) q i + (duty (evalAt n y.1.1.1.2) q j + w)) ↔
    payable pieces (others R g) (matrixForm D.form)
      {q i,q j} (-(∑ l ∈ ({q i,q j} : Finset (Fin n)), evalAt n y.1.1.1.2 l)) := by
  rw [sum_pair (a.separate_mates h k v)]
  have w₀ : evalAt n y.1.1.1.2 i = 0 := by
    simpa only [t,zero_add,evalAt] using p.free _ h
  have w₁ : evalAt n y.1.1.1.2 j = 0 := by
    simpa only [t,zero_add,evalAt] using p.free _ k
  unfold duty
  rw [w₀,w₁]
  constructor
  · rintro ⟨w,b,u⟩
    convert b using 1
    omega
  intro b
  exact ⟨_,b,by omega⟩

end Bound

end NR53.Branched.Rescan.Period
