import NR15.Cedar.Store
import NR15.Cedar.Crop
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Cedar

open NR53 NR53.Front NR53.Phys NR53.Phys.Reader NR53.Phys.Reader.Collect NR53.Branched
open NR53.Branched.Refill NR53.Branched.Restart NR53.Wedge NR53.Repair.Actual Old NR15.Canopy
open NR53.Wedge.Spin NR15.Vote
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n m d o b r p h : ℕ}
  {A : Mat F r p} {w : Fin p → ℤ} {J K : Selection p}
  {S T : Selection r} {L : Prices r h}
  {τ : Reprice.Task (Ordinary.Name p S) n}
  {i j k : Fin n} {x : Tableau F}
  {t : Replace.Packet F} {π s q : Fin n → ℤ}
  {P₀ : FamilyOut F (Fin n)}
  {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α : Spin.Structure (Fin n)}
  {l u : Ordinary.Answer} {v : Addr}
  {z : Depot F} {d₀ : Packing.IndexStack F} {a : Layout p S n}
  {c : Mem F} {e : Fin m ↪ Fin n}
  {y : Refill.File F} {pack : Package F}

variable {R : Restart.Request F} {ν : Reprice.Task (Ordinary.Name p S) m}

set_option maxHeartbeats 1100000 in
theorem station
    (z₀ : Placed ν a e (copy R).1 (copy R).2.1 (copy R).2.2)
    (arc : Archived a α q R.2.1 true R.2.2)
    (b : Restitch.Played (orderTag n R.2.2) α.zone (leafFees n R.2.1))
    (s : Sorted n R.2.2)
    (bits : ∀ i : Fin n, R.2.1.1.2.1 i.val = true ↔ i.val < d) :
    Certified (refresh R).1.width (refresh R).1 := by
  let x := (copy R).1
  let y := (refresh R).1
  have r : y.width = m := z₀.assigned.size
  have f : Crop.Slots e (orderTag n R.2.2) (orderTag m y.tape) := z₀.assigned.slots
  have h : StrictMono e := order_sort (r:=R.1.size) (w:=R.1.includeAt) z₀.assigned bits
  have g := z₀.maps.includes arc.sites
  obtain ⟨_,_,_,p₀,_⟩ := arc.stored
  have v := p₀.taped.span
  rw [Nat.zero_add,← arc.length] at v
  have u : ∀ k < R.2.2.1, Old.area n R.2.2 k ⊆ Set.range e :=
    fun k d i a => g (v.inside k (Nat.zero_le _) d i a)
  have d₀ := legal p₀ arc.length
  have k : Cedar.Legal m y.tape := by
    have u' : y.tape.1 = R.2.2.1 := f.length
    constructor
    · intro k e₁
      have t := e₁.trans_eq u'
      exact lt_of_lt_of_eq (d₀.pos k t) (f.time _ t).symm
    intro k e₁
    have t := e₁.trans_eq u'
    obtain ⟨i,m,o⟩ := d₀.named k t
    obtain ⟨j,rfl⟩ := u k t m
    exact ⟨j,(f.zone _ t j).mpr m,f.pin _ t j o⟩
  change Certified y.width y
  rw [r]
  refine ⟨crop f h s u,k,?_⟩
  intro hn
  refine ranked b f g ?_ h k
  intro i h
  have v : i ∈ realm ν := by
    rw [← z₀.maps.real]
    rw [arc.sites.zone] at h
    exact h
  have r' : (package (copy R)).1.width = m := r
  have p₁ := fees_read (x:=(package (copy R)).1) z₀.mark r'
  change leafFees m (cleanFile (package (copy R)).1 (copy R).2.2).table i = _
  rw [p₁,maskFee,ite_eq_right (real_active ν v)]
  change leafFees m x.table i = _
  rw [show leafFees m x.table = _ from z₀.assigned.fees]
  rfl


end NR15.Cedar
