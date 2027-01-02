import NR53.WallArranged

/-! Decide whether a node lies in a positive cut by reading the stored
rounds. A real pair outside the family gets its own handle. -/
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

def inside (w : Atlas F) (j : ℕ) :=
  NR53.flagged w.1.1.1 (fun k => !decide (belongs w.1 k j = 0))

theorem inside_iff (h : HI.Capture.Ready s Z t a ds w) (x : Node n r N) :
    inside w (HI.ident x) = true ↔ ∃ H ∈ cuts s Z t a, x ∈ H := by
  have q := h.grading.chart
  simp only [inside,flagged_iff,Bool.not_eq_true',decide_eq_false_iff_not,q.height]
  constructor
  · rintro ⟨k,l,m⟩
    obtain ⟨j,e⟩ := Nat.exists_eq_succ_of_ne_zero m
    have u : x ∈ HI.Capture.part (HI.Capture.pos n r N) (w.1.2.2.1 (k+1)) j :=
      in_part.mpr e
    exact ⟨_,q.valid _ l _ ⟨_,u⟩,u⟩
  · rintro ⟨H,m,g⟩
    obtain ⟨l,_,_,_,_,e⟩ := q.birth H m
    exact ⟨_,l,by rw [(e x).mp g];omega⟩

omit [Field F] [DecidableEq F] in
theorem maximal_above {H : Finset (Node n r N)} (m : H ∈ cuts s Z t a) :
    ∃ K : ↥(maxima s Z t a), H ⊆ K.val := by
  let U := (cuts s Z t a).filter (fun L => H ⊆ L)
  have e : H ∈ U := mem_filter.mpr ⟨m,Subset.rfl⟩
  obtain ⟨K,mk,b⟩ := exists_max_image U card ⟨H,e⟩
  obtain ⟨v,u⟩ := mem_filter.mp mk
  refine ⟨⟨K,mem_filter.mpr ⟨v,fun L w sub => ?_⟩⟩,u⟩
  exact eq_of_subset_of_card_le sub (b _ (mem_filter.mpr ⟨w,u.trans sub⟩))

theorem outside_iff (h : HI.Capture.Ready s Z t a ds w) (x : Node n r N) :
    inside w (HI.ident x) = false ↔ ∀ i : ↥(maxima s Z t a), x ∉ i.val := by
  rw [← Bool.not_eq_true,inside_iff h]
  constructor
  · exact fun e i m => e ⟨i.val,(mem_filter.mp i.property).1,m⟩
  · rintro e ⟨H,m,g⟩
    obtain ⟨K,l⟩ := maximal_above m
    exact e K (l g)

theorem handle_out (h : HI.Capture.Ready s Z t a ds w) (c : Contacts h₀ t a ps)
    (i : (Γ)) : inside w ((key₀) i) = false := by
  rw [handle,lookupBud_eq c,outside_iff h]
  rcases i with i|e
  · exact fun K => (bud_external c i).2 K.val (mem_filter.mp K.property).1
      (mem_filter.mp K.property).2
  · exact e.property

theorem from_bud (h : HI.Capture.Ready s Z t a ds w) (c : Contacts h₀ t a ps)
    {q : Node n r N × Node n r N} (m : q ∈ keptPairs s Z t a)
    (e : inside w (HI.ident q.2) = false) :
    ∃ i : ↥(maxima s Z t a), (key₀) (.inl i) = HI.ident q.2 := by
  have f := (outside_iff h q.2).mp e
  have v := c.reduced_external_buds
  obtain ⟨H,mx,top,u⟩ := (v.characterization (v := q.2)).mp
    ⟨⟨q,m,Or.inr rfl⟩,fun L p a => f ⟨L,mem_filter.mpr ⟨p,a⟩⟩⟩
  let i : ↥(maxima s Z t a) := ⟨H,mem_filter.mpr ⟨mx,top⟩⟩
  refine ⟨i,?_⟩
  rw [handle,lookupBud_eq c]
  exact congrArg HI.ident ((v.unique_boundary mx).unique (bud_spec c i) u)

end NR53.Ladder.Wall
