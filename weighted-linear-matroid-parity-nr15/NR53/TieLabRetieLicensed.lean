import NR53.TieLabGaugeEnd
import NR53.LeadCompleted
import NR53.LeadFull

/-! The postorder rules need distinct pair names only as mathematical witnesses, allowing a local ground set of arbitrary type. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Retie
open Matrix Finset Skew Wedge Phys Front Classical
variable {F Y : Type} [Field F] {n : ℕ} {i j s : Fin n}
  {o b k m : ℕ} {K C D J : Matrix (Fin n) (Fin n) F}
  {W M N : (Fin n → F) →ₗ[F] (Fin n → F)}
  {color : Fin n → Bool} {v x : Fin n → F} {P d : Fin n → ℤ}
variable {u : Route F n Y}
open Wedge.Spin Phys.Reader Branched Phys.Reader.Collect.ByOwner
variable {X : Type} [Fintype X] {τ : Reprice.Task X n} {a : ℕ} [DecidableEq F]
  {π p σ : Fin n → ℤ} {κ : Replace.Packet F} {β : Spin.Structure (Fin n)}
  {z : Cabinet F} {T : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r : Bool} {root : Fin n → Fin n}
variable [NeZero n] {y : Refill.File F} {L : Set (Fin n)} {l : ℤ}
  {H₀ : Form F (Fin n → F)} {labels : Mem ℕ} {fees : Mem ℤ}
open Old
variable {B E A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {A H : Form F (Fin n → F)} {T₁ : FamilyOut F (Fin n)} {q : Fin n → ℤ}
  {Z : List (Fin n)} {ρ : Wedge.Spin.Session F (Fin n)}

def tips (τ : Reprice.Task X n) : Mem ℕ :=
  fun i => if h : i < Fintype.card X then
    (τ.fst ((Fintype.equivFin X).symm ⟨i,h⟩)).val else 0

theorem tip_at (τ : Reprice.Task X n) (k : X) :
    tips τ ((Fintype.equivFin X) k).val = (τ.fst k).val := by
  simp [tips]

def anyName (X : Type) [Fintype X] (n : ℕ) (_ : Fin n) (_ : Fin (Fintype.card X)) : Prop := True

theorem name_all (h : β.Pairs (PairId τ)) :
    β.Pairs (Restitch.leafTag (anyName X n) (Recording.label τ) (tips τ)) := by
  induction β with
  | void => trivial
  | pair j i =>
    obtain ⟨k,rfl,rfl⟩ := (show PairId τ j i from h)
    exact ⟨by simp [Recording.label],by simp [Recording.label],_,tip_at τ k,trivial⟩
  | merge _ _ t v => exact ⟨t h.1,v h.2⟩
  | stretchBy _ _ t => exact t h

theorem setup (w : y.width = n) (u : y.rows ≤ n)
    (lab : ∀ i, y.root i.val = (Recording.label τ i).val) (v : Restitch.Priority y n) :
    Restitch.Setup y (Fintype.card X) (tips τ) (Recording.label τ) := by
  have m := Fintype.card_congr τ.place
  simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at m
  refine ⟨w,u,by omega,by omega,lab,Reader.binary τ,?_,?_,?_,v⟩
  · intro i
    simp [Recording.label]
  · intro i h
    change τ.snd (τ.name i) = i at h
    exact ⟨τ.fst (τ.name i),by simp [Recording.label,h],fun z => τ.diff _ (z.trans h.symm)⟩
  intro i j t
  have z (i : Fin (Fintype.card X)) :
      y.root (tips τ i.val) = (τ.snd ((Fintype.equivFin X).symm i)).val := by
    have b := tip_at τ ((Fintype.equivFin X).symm i)
    rw [Equiv.apply_symm_apply] at b
    rw [b,lab]
    simp [Recording.label]
  dsimp only at t
  rw [z,z] at t
  exact (Fintype.equivFin X).symm.injective
    (congrArg Prod.fst (τ.place.injective (Fin.ext t)))

/-! An empty exchange with zero active matrix has the full preconditions of the compressed postorder solver. -/
theorem closed_empty (β : Spin.Structure (Fin n)) : β.Closed [] := by
  induction β with
  | void => trivial
  | pair => simp [Spin.Structure.Closed]
  | merge _ _ t v => exact ⟨t,v⟩
  | stretchBy _ _ t => exact t

theorem prepared (z : Footprint r κ β root π p (Branched.signs color) J C M)
    (cost : ∀ i, π i = fees i.val) (v : Twins root (Branched.signs color)) :
    ∃ T B A, Postorder.Prepared (job n κ fees) (Equiv.refl (Fin n)) r β π p
      (Branched.signs color) T B A [] [] := by
  obtain ⟨T,B,A,k,_,l,b,_⟩ := z.saved
  have same := z.pairs.charge (s:=Branched.signs color) (fun i _ j _ => v i j)
  refine ⟨T,B,A,k,z.size,?_,sign_odd _,same,l,b,closed_empty _,.nil,
    fun i h => False.elim (List.not_mem_nil h),.nil,fun i h => False.elim (List.not_mem_nil h),
    by simp,?_⟩
  · refine ⟨fun i => (cost i).symm,?_,?_⟩
    · intro i
      exact iff_of_false Bool.false_ne_true List.not_mem_nil
    intro i h
    exact False.elim (List.not_mem_nil h)
  intro x _
  funext i
  exact False.elim (List.not_mem_nil i.property)

/-! The tie-breaking rule after an empty exchange holds even on an isolated component. Its proof uses the logical page with replayed contact matrices. -/
theorem rules (e : Footprint true κ β (Recording.label τ) π p (tones n a) J C M)
    (u : a ≤ n) (h : Restitch.Played (orderTag n κ) β.zone π)
    (lab : ∀ i, labels i.val = (Recording.label τ i).val)
    (cost : ∀ i, π i = fees i.val) :
    ∃ bks, ∀ j < κ.1, Restitch.FollowsAt (page n a labels fees κ bks) n j := by
  obtain ⟨P,B,H,k,_,_,b,_⟩ := e.saved
  let y := page n a labels fees κ (memo n a κ (forestForm H B))
  let f := Function.Embedding.refl (Fin n)
  have s : Crop.Slots f (orderTag n κ) (Refill.tag y n) :=
    ⟨rfl,fun _ _ _ => Iff.rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ _ t => t,
      fun _ _ _ => rfl⟩
  have t := h.ordering (x:=y) s (fun i _ => ⟨i,rfl⟩) (fun i _ => (cost i).symm)
  have g := setup (τ:=τ) (y:=y) rfl u lab t.priority
  obtain ⟨γ,T',v,l,q,_⟩ := (open_memo (a:=a) (labels:=labels) (fees:=fees) k e.size b).orient
    (paired k.taped.built e.pairs) (sign_odd _)
  refine ⟨memo n a κ (forestForm H B),?_⟩
  intro j w
  apply Restitch.all_rules g q (name_all l) (fun i _ => cost i) (fun _ _ => rfl)
    (by intro _ c;omega) j (Nat.zero_le j)
  rw [zero_add,v.nodes,← e.size]
  exact w

/-! A local packet with a complete leaf layout satisfies the same pin-reuse condition as a global exchange. -/
set_option maxHeartbeats 1000000 in
theorem licensed (z : Footprint r κ β (Recording.label τ) π p (tones n a) J C M)
    (u : a ≤ n) (cost : ∀ i, π i = fees i.val)
    (v : Twins (Recording.label τ) (tones n a)) :
    Restart.Licensed (job n κ fees) (Equiv.refl (Fin n)) (tones n a) [] := by
  obtain ⟨T,B,A,k⟩ := prepared (color:=rowBits n a) z cost v
  obtain ⟨D,N,_,x,h⟩ := pack (color:=rowBits n a) z cost v
  let names := padAxes (fun i => (Recording.label τ i).val) 0
  obtain ⟨d,l⟩ := rules x u h (labels:=names) (fun i => pad_axis _ _ i) cost
  let y := page n a names fees (next n κ fees) d
  let f := Function.Embedding.refl (Fin n)
  have s : Crop.Slots f ((job n κ fees).next (Equiv.refl (Fin n))) (Refill.tag y n) :=
    ⟨rfl,fun _ _ _ => Iff.rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ _ t => t,
      fun _ _ _ => rfl⟩
  have b := Restitch.traced k s (fun i _ => ⟨i,rfl⟩) (by
    intro i _
    change tones n a i = Restitch.sideAt [] (tones n a) i
    simp [Restitch.sideAt,onSide]) l
  refine ⟨_,_,_,_,_,_,_,_,k,?_⟩
  intro Y e cut len lag y w
  exact b.reuses k y (w.broad k y)

end NR53.Repair.Actual.Retie
