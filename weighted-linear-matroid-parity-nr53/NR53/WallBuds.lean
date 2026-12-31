import NR53.WallDepot

/-! The physical bud address is a unique group identifier. Its level
and side determine the start and parity bits of the whole chain. -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace NR53.Ladder.Wall
open Finset UMP.HI UMP.HI.Reverse UMP.HI.PhaseLink UMP.HI.PhaseLink.Reduced
open UMP.HI.Face.Stair UMP.HI.Face.Stair.Layout UMP.Dictionary
open Bands Ordinary
variable {F : Type} [Field F] [DecidableEq F] {n r a b k N : ℕ}
    {s : Selection n} {Z : Selection r} {A : Mat F r n} {u : Answer}
    {t : UMP.HI.State (Node n r N) F}
    {ps : List (UMP.Frozen.Pivot (Node n r N))} {T : UMP.Stored.Packed F s Z}
    {x y : Node n r N} {ds : List (Step2 (Node n r N))}
    {o : WallOutput s Z t a} {v : Feed F}
open Ordinary.HI.Capture
variable {X : Type} {ι : Type*} {U : ι → ℝ}
  {w : Atlas F}
local notation "Λ" => Node n r N ⊕ Node n r N
local notation "Γ" => ShellGroup s Z t a

variable {L : ShellGroup s Z t a → ℕ} {m : Menu (ShellGroup s Z t a) n}
    {code : ShellGroup s Z t a → ℕ} {z : Item F}
local notation "R₀" => readPorts s Z t a
local notation "A₀" => Ports.matrix (R₀) (gradedForm s Z t a (ds.map Step2.pivot))
local notation "st₀" => Ports.start (R₀)
local notation "tp₀" => tipBit s Z t a

variable {bank : Bank F} {src : Source}
local notation "md₀" => WallOutput.lists o (readCutoff s Z t a)
local notation "q₀" => kit w bank a n src

variable {stock : Depot F} {i₀ j₀ : ℕ} {slot : ShellGroup s Z t a}
local notation "mdL" => ceiling (md₀)
local notation "mdS" => staged (md₀)
local notation "key₀" => handle s Z t a

variable {h₀ : UMP.Augment.Completed A s Z}

omit [DecidableEq F] in
theorem handle_unique (c : Contacts h₀ t a ps) :
    Function.Injective (key₀) := by
  unfold handle
  rw [lookupBud_eq c]
  intro i j eq
  have b := HI.ident_inj eq
  rcases i with i|i <;> rcases j with j|j
  · exact congrArg Sum.inl (bud_injective c b)
  · exact (bud_unreal c i (.inl (j.val,false)) b).elim
  · exact (bud_unreal c j (.inl (i.val,false)) b.symm).elim
  · exact congrArg Sum.inr (Subtype.ext (Prod.mk.inj (Sum.inl.inj b)).1)

omit [DecidableEq F] in
theorem handle_port (c : Contacts h₀ t a ps) (i : (Γ)) :
    HI.Capture.Port s Z t a (lookupBud s Z t a i) := by
  rw [lookupBud_eq c]
  rcases i with i|i
  · obtain ⟨q,l,_,_,eq⟩ := bud_spec c i
    rw [eq]
    exact HI.Capture.Port.bud _ l
  · exact HI.Capture.Port.real i.val false

theorem handle_bound (u : HI.Capture.Ready s Z t a ds w) (i : (Γ)) :
    (key₀) i < w.1.1.2 := by
  rw [u.grading.chart.width]
  exact HI.size_id _

theorem handle_info (c : Contacts h₀ t a ps) (u : HI.Capture.Ready s Z t a ds w)
    (i : (Γ)) :
    let p := tagAt w ((key₀) i)
    stride w - HI.Capture.color w p = (st₀) i ∧
    1-parity p = (tp₀) i ∧ Codes s Z t a (basePoint p 1) ((R₀).bud i) := by
  have q : Both s Z t a (tagged s Z (lookupBud s Z t a i)) := by
    unfold Both tagged Named.tag
    cases (Reverse.setup s Z N).base (lookupBud s Z t a i) <;> exact handle_port c i
  dsimp only [handle]
  rw [← u.address,u.shade q]
  refine ⟨?_,?_,codes_single q 1⟩
  · unfold stride
    rw [u.grading.chart.height]
    unfold slotLevel tagged Named.tag
    cases (Reverse.setup s Z N).base (lookupBud s Z t a i) <;> rfl
  · rw [lookupBud_eq c]
    have e := bud_side c i
    have l := tipBit_le i
    unfold tagged Named.tag
    cases h : (Reverse.setup s Z N).base (bud c i) <;>
      simp [coord,parity,h] at e ⊢ <;> omega

end NR53.Ladder.Wall
