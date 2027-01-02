import NR15.Flag.RTRun
import NR15.Tier.SwPairs

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.RT
open NR15.Radius NR15.Height NR15.Tier.Track
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Old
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

variable {α γ : Spin.Structure (Fin n)} {T' : FamilyOut F (Fin n)}
  {B₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {π' p' σ' : Fin n → ℤ} {chk : Check F (Fin n)} {Y₀ : Set (Fin n)}
  {F₀ : Form F (Fin n → F)} {G : Matrix (Fin n) (Fin n) F}


variable {Z Z' : List (Fin n)} {init : Fin n → ℤ} {cuts : Postorder.Split.Table}
  {S : Finset (Fin n)}
local notation "r₀" => Old.replay τ y H₀
local notation "c₀" => rowBits n (Refill.File.rows y)

/-- An actual flip, with a surviving nonscalar response at the quoted price. -/
def Signal (root : Fin n → Fin n) (S : Finset (Fin n)) (π : Fin n → ℤ)
    (H : Form F (Fin n → F)) (u : Route F n Y) (k : ℕ) :=
  ∃ Z : List (Fin n), Z.Nodup ∧ Z ≠ [] ∧
    (∀ i ∈ Z, ∀ j, root i = root j → j ∈ Z) ∧
    (∀ i ∈ Z, i ∈ S ∧ i ∈ u.zone k) ∧
    Reaches (u.price (k+1)) (weight π Z)
      (push (u.basis (k+1)) (H.C (term F Z.reverse)))

theorem as_pick (b : Built r β π p σ T A₀) (g : respects root β)
    (t : β.zone = Set.univ) (d : Z.Nodup)
    (h : ∀ i ∈ Z, ∀ j, root i = root j → j ∈ Z) :
    ∃ Q, Pick β Q ∧ Z.Perm Q := by
  obtain ⟨Q,a,w⟩ := take_pairs g (Z:=Z)
    (fun i j v => ⟨fun r => h _ r _ v,fun r => h _ r _ v.symm⟩)
  exact ⟨Q,a,(List.perm_ext_iff_of_nodup d (b.distinct a)).mpr
    (fun i => by rw [w,t]; simp)⟩

theorem raw_prior (h : Prior τ y r π J H₀ (o+1) β T A₀)
    (w : Row r₀ c₀ o) (g : physical H₀ = J) (v : ∀ i ∈ Z, i ∈ (r₀).zone o) :
    raw A₀ Z = push ((r₀).basis (o+1)) (H₀.C (term F Z.reverse)) := by
  have a := h.tape.clean.built
  have j : (form A₀).C (term F Z.reverse) = H₀.C (term F Z.reverse) := by
    apply OnAxes.form_eq (Spin.term_in (L:=(r₀).zone o)
      (fun i d => v i (List.mem_reverse.mp d)))
    intro i e j z
    change physical (form A₀) i j = physical H₀ i j
    rw [h.same_change,onChildren_same ((w.join i j).mpr (.inr ⟨e,z⟩)),g]
  rw [raw,factor a.operator (vac_ne a.confined.one),a.confined.one,mul_one,j,h.basis]

theorem issued (h : Prior τ y r π J H₀ (o+1) β T A₀)
    (w : Segment r₀ c₀ o b s) (g : physical H₀ = J)
    (v : Signal (Recording.label τ) S π H₀ r₀ o) :
    ∃ Q, Pick β Q ∧ Q ≠ [] ∧ (∀ i ∈ Q, i ∈ S ∧ i ∈ (r₀).zone o) ∧
      Reaches ((r₀).price (o+b)) (weight π Q)
        (push ((r₀).basis (o+b)) (H₀.C (term F Q.reverse))) := by
  obtain ⟨Z,d,e,j,t,k⟩ := v
  obtain ⟨Q,a,z⟩ := as_pick h.tape.clean.built h.pairs h.full d j
  have u (i) (r : i ∈ Q) := t i (z.mem_iff.mpr r)
  refine ⟨Q,a,fun r => e (List.perm_nil.mp (r ▸ z)),u,?_⟩
  have b₀ : ((Refill.tag y n).flags o).1 = ((Refill.tag y n).axes ((r₀).top o)).val := by
    obtain ⟨j,v,_⟩ := h.tape.taped.span.active o (Nat.zero_le _) (by rw [h.nodes];omega)
    change (y.tape.2.1.2 o).1 = (pin n y.tape o).val
    change (y.tape.2.1.2 o).1 = j.val at v
    simp [pin,v,j.isLt]
  obtain ⟨f,c,y₀,y₁⟩ := last_peak h.tape (Refill.odd _ _) a (Nat.zero_le _)
      (by rw [h.nodes,Nat.zero_add]) (fun i d => (u i d).2) b₀
  have v₀ := raw_prior h (w.rows 0 w.positive) g (Z:=Q) (fun i d => (u i d).2)
  rw [v₀] at c y₁
  apply conserved w c y₀ y₁ (mod_two _ (Refill.odd _ _) _ (even a))
  intro f₀
  obtain ⟨x₁,q⟩ := Spin.term_perm (F:=F) ((List.reverse_perm Z).trans
    (z.trans (List.reverse_perm Q).symm))
  rw [q,map_smul,map_smul,show weight π Z = weight π Q from (z.map π).sum_eq] at k
  exact k.scalar (f₀ ▸ wipe_leading c)


end NR15.Flag.RT
