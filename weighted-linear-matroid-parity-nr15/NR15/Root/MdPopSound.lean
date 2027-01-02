import NR15.Flag.RTEcho
import NR15.Tier.BzStorm
import NR15.Tier.ZaEcho
import NR15.Root.MdVisible
import NR15.Marks.Moved
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1250000
noncomputable section
namespace NR15.Root.Cargo.Audition
open NR53 NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred
open NR53.Skew NR53.Branched NR53.Wedge.Spin.Deferred.Nested
open NR15.Flag.RT NR15.Tier.Track NR15.Height
open NR53.Repair.Actual.Middle.Veil.Pinnacle.Express
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n : ℕ} [NeZero n]
    {i j : Fin n} {d r o t : ℕ} {S : Selection r} {X₁ J : Selection d}
    {p q s π : Fin n → ℤ} {b : Bool}
    {α β : Spin.Structure (Fin n)} {c : Upper (Fin n)}
    {P Q : FamilyOut F (Fin n)} {B E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
    {ρ : Fin n → Fin n} {L Δ : Set (Fin n)} {leg : Layout d S n}
    {R : Fin n → Fin n → Prop} {gate : Set (Fin n) → Prop} {chk : Check F (Fin n)}
    {X Y : List (Fin n)}



def One (Δ : Set (Fin n)) (_ j : Fin n) := j ∈ Δ

theorem closed (leg : Layout d S n) (X₁ J : Selection d)
    (i j : Fin n) (w : mates leg i j) :
    i ∈ NR15.Marks.axes leg X₁ J ↔ j ∈ NR15.Marks.axes leg X₁ J := by
  obtain ⟨k,b,rfl,rfl⟩ := w
  constructor
  · rintro ⟨t,h,u,f⟩
    have e : t = k := congrArg Prod.fst (leg.pair f)
    exact ⟨k,e ▸ h,!b,rfl⟩
  rintro ⟨t,h,u,f⟩
  have e : t = k := congrArg Prod.fst (leg.pair f)
  exact ⟨k,e ▸ h,b,rfl⟩

theorem pick (u : α.Pairs R) (cl : ∀ i j, R i j → (i ∈ Δ ↔ j ∈ Δ)) :
    ∃ Y, Pick α Y ∧ Exactly Δ α.zone Y := by
  induction α with
  | void => exact ⟨[],.void,by simp [Exactly,Spin.Structure.zone]⟩
  | pair i j =>
    have h := cl i j u
    by_cases a : i ∈ Δ
    · refine ⟨[i,j],.full,fun k => ?_⟩
      simp only [List.mem_cons,List.not_mem_nil,or_false,Spin.Structure.zone,Set.mem_insert_iff,
        Set.mem_singleton_iff]
      grind
    refine ⟨[],.empty,fun k => ?_⟩
    simp only [List.not_mem_nil,Spin.Structure.zone,Set.mem_insert_iff,Set.mem_singleton_iff]
    grind
  | merge α β ia ib =>
    obtain ⟨X,a,x⟩ := ia u.1
    obtain ⟨Y,b,y⟩ := ib u.2
    refine ⟨X++Y,.both a b,fun i => ?_⟩
    rw [List.mem_append,x,y,Spin.Structure.zone,Set.mem_union]
    tauto
  | stretchBy l α ih =>
    obtain ⟨Y,p,e⟩ := ih u
    exact ⟨Y,.high p,e⟩

theorem select (u : c.full.Pairs R) (cl : ∀ i j, R i j → (i ∈ Δ ↔ j ∈ Δ))
    (dis : Disjoint c.zone c.hidden) :
    ∃ Y, Upper.Select ρ c Y ∧ Exactly Δ c.zone Y := by
  induction c with
  | real α =>
    obtain ⟨Y,p,e⟩ := pick (α:=α) u cl
    exact ⟨Y,.real p,e⟩
  | cut l α =>
    refine ⟨[],.empty,fun i => ?_⟩
    exact ⟨fun h => (List.not_mem_nil h).elim,fun h => (Set.disjoint_left.mp dis h.1 h.1).elim⟩
  | merge c d ia ib =>
    have x : Disjoint c.zone c.hidden := dis.mono (fun _ h => .inl h) (fun _ h => .inl h)
    have y : Disjoint d.zone d.hidden := dis.mono (fun _ h => .inr h) (fun _ h => .inr h)
    obtain ⟨X,a,x⟩ := ia u.1 x
    obtain ⟨Y,b,y⟩ := ib u.2 y
    refine ⟨X++Y,.both a b,fun i => ?_⟩
    rw [List.mem_append,x,y]
    change _ ↔ (_ ∨ _) ∧ _
    tauto
  | rise l c ih =>
    obtain ⟨Y,p,e⟩ := ih u dis
    exact ⟨Y,.high p,e⟩

theorem audible_echo (a : Audible (One Δ) Δ L π p B)
    (x : Y.Nodup) (y : Exactly Δ L Y)
    (h : ∃ z, Exposure p s (weight π Y) (weight s Y) (raw B Y) z) :
    Echo Δ L π p 0 B := by
  rintro ⟨i,m,k⟩
  obtain ⟨X,g,d,u,v,r⟩ := a ⟨i,k,m⟩
  obtain ⟨j,b⟩ := List.exists_mem_of_ne_nil _ d
  have e := (List.perm_ext_iff_of_nodup g x).mpr
    (fun l => (show l ∈ X ↔ l ∈ L ∧ l ∈ Δ from
      ⟨fun w => (v l w).symm,fun w => u _ b l w.1 w.2⟩).trans (y l).symm)
  obtain ⟨_,q⟩ := Spin.term_perm (F:=F) ((List.reverse_perm X).trans
    (e.trans (List.reverse_perm Y).symm))
  rw [NR15.Height.raw,q,map_smul,show weight π X = weight π Y from (e.map π).sum_eq] at r
  obtain ⟨z,hz⟩ := h
  refine ⟨Y,0,z,x,y,hz.forget_side,fun w => r.scalar ?_⟩
  exact w ▸ wipe_leading hz

end NR15.Root.Cargo.Audition
