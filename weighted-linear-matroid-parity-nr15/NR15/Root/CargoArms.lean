import NR15.Root.CargoRelay

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Cargo
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
open Display Pile
variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {K : Matrix I I F} {S U W Q : Finset I} {h : I → I} {χ : I → Bool} {ι ρ : I → ℕ}
    {x y : I} {f : I → F} {L : Flag.Sequence I F}
    {A : Flag.Inventory F} {j₀ : Flag.Label F} {q : Section I F}
    {m n i j X p r b t : ℕ} {ε : ℝ} {s s₀ : Stack}
    {wire : Wires.Flagged F} {own values : Mem ℕ} {paint : Mem Bool} {control : Mem F}
    {D : Port.Factors F} {J : Job F (TF.Request F) (Loom.Package F)} {l : List I}

variable {v : Desk F} {s₁ : Stack} {δ : 0 < ε} 

variable {B C : Gate.Board} {Y Y' : Display.Cards F} {z z' : Carrier.Notes F}
    {places : ℕ → Gate.Place} {G H : Finset ℕ}
open Hall Carrier

variable (w : ArmLine h ρ S x l ι χ m s paint)
include w
local notation "cur" => Gate.extent B
local notation "lane" => zone B (Prod.fst s)
local notation "pins" => pinPlace (cur) t b s (ι x) paint
local notation "output" => grow B (Prod.fst s) (pins)

theorem arm_ids : Set.InjOn (yAt (cur) s) (lane) := by
  let e : ℕ → Role I ℚ := fun _ => .source x
  have g := w.valid (B:=B) (K:=(0 : Matrix I I ℚ)) (e:=e)
  intro i p j q y
  obtain ⟨a,d,_,u,k⟩ := w.forms (e:=e) p
  obtain ⟨a',d',_,u',k'⟩ := w.forms (e:=e) q
  have h := w.distinct d d' (k.symm.trans (y.trans k'))
  subst a'
  exact g.unique _ p _ q _ _ _ u u'

theorem arm_charge (a : Gate.sources B ≤ (cur)) (d : s.1+1 = S.card) :
    charge (output) ≤ charge B + 3*(rich h χ S).card := by
  let G := (lane).filter fun i => paint (yAt (cur) s i)
  let H := bonus (cur) (decide (χ x = true ∨ 2 < S.card))
  have c : G.card ≤ (rich h χ S).card := by
    have q : G.image (yAt (cur) s) ⊆ (rich h χ S).image ι := by
      intro j p
      obtain ⟨k,z,rfl⟩ := mem_image.mp p
      obtain ⟨r,t⟩ := mem_filter.mp z
      obtain ⟨y,p,_,_,f⟩ := w.forms (e:=fun _ => (Role.source x : Role I ℚ)) r
      rw [f,w.color _ p] at t
      exact mem_image.mpr ⟨y,in_rich.mpr ⟨p,.inl t⟩,f.symm⟩
    rw [← card_image_iff.mpr ((arm_ids w).mono (show (↑G : Set ℕ) ⊆ (lane) from filter_subset ..))]
    exact (card_le_card q).trans card_image_le
  have h₀ : H.card ≤ (rich h χ S).card := by
    unfold H bonus
    split
    next v =>
      rw [card_singleton]
      exact rich_pos w.arms.star.mem ((of_decide_eq_true v).imp_right (flag_fork w.arms.star))
    simp
  refine (grow_charge (G:=G) (H:=H) a ?_ ?_).trans (Nat.add_le_add_left (by omega) _)
  · intro i p q
    rw [Gate.hue,grow_new p] at q
    exact mem_filter.mpr ⟨p,q⟩
  intro i p q
  rw [Gate.ink,Gate.family,grow_new p] at q
  rw [Gate.family,grow_new p]
  change paint (ι x) = true ∨ (cur) ≠ i at q
  rw [w.color _ w.arms.star.mem] at q
  have y : χ x = true ∨ 2 < S.card := q.imp_right
    (fun x => by obtain ⟨g,l⟩ := in_zone.mp p; omega)
  change (cur) ∈ H
  simp [H,bonus,y]

end NR15.Root.Cargo
