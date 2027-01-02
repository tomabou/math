import NR15.Tier.XjRead
import NR53.TieLabGaugeTrim
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Coat
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Old
open Finset Matrix Module Skew Skew.Hubs Front Wedge Wedge.Spin Phys Classical Packing
open Phys.Bands Wedge.Spin.Fold Phys.Reader Branched Branched.Reduce
open Postorder Postorder.Split Contacts.Remap
variable {F : Type} [Field F] [DecidableEq F] {n m k l o d t : ℕ}
  {κ κ' : Replace.Packet F} {lit : Mem Bool} {γ : Fin n → Bool}
  {x : Postorder.Job F} {δ : Postorder.Split.Table}
  {ys xs : List (Slip F (Fin n))} {a b c : Slip F (Fin n)}
  {v w : Stamp n} {L : Set (Fin n)} {i j : Fin n}

variable {S : Set (Stamp n)} {z : Fin n → F}
  {a₀ : Slip F (Fin n)} {d₀ : ℤ}

open NR15.Radius
variable [NeZero n] {y : Refill.File F} {root : Fin n → Fin n}
  {H₀ : Form F (Fin n → F)}
local notation "R" => Old.route root y H₀

open Gauge
variable {X : Type} [Fintype X] {τ : Reprice.Task X n}
  {β : Spin.Structure (Fin n)} {π p σ : Fin n → ℤ}
  {J C : Matrix (Fin n) (Fin n) F} {M : (Fin n → F) →ₗ[F] (Fin n → F)}
  {r : Bool} {fees : Mem ℤ}


theorem no_mix (g : Partners (peer τ) xs)
    (u : ∀ a ∈ xs, i ∉ a.domain) :
    totalMix (peer τ) xs i = (1,0) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have e := g a (List.mem_cons_self ..)
    have t : i ≠ peer τ a.center := by
      intro h
      apply u a (List.mem_cons_self ..)
      rw [h,e.1]
      exact .inr rfl
    rw [totalMix,List.foldr_cons,mix,ite_eq_right t]
    exact ih (fun a h => g a (List.mem_cons_of_mem _ h))
      (fun a h => u a (List.mem_cons_of_mem _ h))

theorem in_packet (d : Read (orderTag n κ) 0 xs) (h : a ∈ xs) :
    ∃ k < κ.1, Old.area n κ k = a.domain := by
  induction xs with
  | nil => simp at h
  | cons b xs ih =>
    rw [Read,Nat.zero_add] at d
    rcases List.mem_cons.mp h with rfl|r
    · exact ⟨_,d.1.valid,Set.ext d.1.area⟩
    exact ih d.2 r

theorem quiet_map (e : Footprint r κ β (Recording.label τ) π p σ J C M)
    (odd : ∀ i, σ i % 2 = 1) (fee : ∀ i, π i = fees i.val)
    (h : ThickAt κ i) (j : Fin n) :
    axesMap τ (Gauge.trim n κ fees).2.1 i j = (1 : Matrix (Fin n) (Fin n) F) i j := by
  obtain ⟨T,A₀,H,g,_⟩ := e.saved
  obtain ⟨xs,k,_,u,α,Q,v,m,_⟩ := Fold.ByOwner.forest g odd
  have old := e.size.trans k.symm
  have z := Reduce.stack u old
  have p₀ := lift_respects m.toSimilar e.pairs
  have d := pair_slips v p₀
  have f : Reduce.Peel.Gathers (peer τ) (Fold.fold xs) π (Gauge.trim n κ fees) :=
    Reduce.Peel.gather z d (fun i => (fee i).symm)
  have x (a) (l : a ∈ twos (Fold.fold xs)) : i ∉ a.domain := by
    intro r
    obtain ⟨a₀,b⟩ := List.mem_filter.mp l
    have p := (Collect.Balance.subfold xs).subset (List.mem_map.mpr ⟨a,a₀,rfl⟩)
    obtain ⟨c,k,g⟩ := List.mem_map.mp p
    have y := congrArg Prod.fst g
    obtain ⟨o,t,l⟩ := in_packet u k
    have s : Old.area n κ o = a.domain := l.trans y
    apply h o t (s.symm ▸ r)
    rw [s]
    simpa [Fold.tiny] using b
  rw [read_mix f.2.1,byPair,Matrix.of_apply,no_mix d x]
  simp [axis,Matrix.one_apply,Pi.single_apply,eq_comm]

end NR15.Coat
