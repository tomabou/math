import NR15.Root.Watch

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Booth
open NR53 NR15.Run Finset NR15.Root.Flag Flag.Symbol Flag.Symbol.Sheet
open NR15.Root.Index (Job)
open NR15.Root.Loom NR15.DP NR53.Skew Matrix Module
open NR15.Root.Flag.Wires (evaluate write)

variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {i j k l a b c m n p q r h : ℕ} {d u z : Bool}
    {v : ℕ → I → F} {f g : I → F} {χ : I → Bool} {price : I → ℤ} {η : ℕ → Finset I}
    {K : Matrix I I F} {owner : I → I} {ρ : I → ℕ} {G : Finset I} {e : I → ℕ}
    {X D V R : Finset ℕ} {S T Q U : Finset I}
    {J J₁ J₂ : Net.Plan} {B : Block I F} {W : Stages I F} {Y : Sequence I F}

variable {w : Rack I F}

variable (s : Framed w) (v₀ : Spotted w K f) (p₀ : Painted w K f χ price a)

variable {Z Z' : List (Net.Token I F)} {t t' : Net.Token I F}
    {H : PathList I F} {Y₀ : Cards I (PathList I F)} {Y₁ : Real I (PathList I F)}
    {Q₁ : Real I (Gate I F)} {M₁ : Set (I → F)}
open DNS.Spine

variable (b₀ : Stretch w a b Z)

variable {j₀ k₀ : I} {l₀ : Section I F} {U₁ : List I}
  (s₁ : Stars K owner) (fill : Saturated K owner f)

variable (y : Parade w K owner ρ a T J W)
    (u₀ : Scanned w K f a H) (d₀ : Front K owner ρ S T Y₁ Y₀ H)

variable (total : Parade w K owner ρ 2 univ J W)
    (floor₀ : Floored w) (upper : (w.pegs.image w.root).card ≤ Fintype.card I)
    (pin : ∃ q, End univ f q)
    {o : Mem ℕ} {Z₀ : Net.Deck I F}

variable (wnd : Watch w K owner ρ f a (U ∪ T) Z₀ H)
    (stall : Stall w K owner ρ a b (.second U j₀) Q₁ Z)
    (proper : U = univ → f j₀ ≠ 0) (away : Disjoint U T)
    (later : Later K ((Section.second U j₀ : Section I F).W) T)
    (par : Parade w K owner ρ b T J₁ W)
    (arms : Arms owner ρ U j₀ U₁) (members : Z.map Prod.fst = U₁.map (rowArm F j₀))

include s s₁ wnd stall away later par
theorem entry_before (p : Z'.Sublist Z) :
    Entry (w.sheet K f) f w.vec w.label (w.R K f) (w.V K f)
      (J₁ ++ Net.inquire Z' w.ptr)
      (windows K W ((Net.batch K Z₀ Z).map Prod.fst) ++
        zip fold (Z₀.map Prod.fst) (Z'.map Prod.fst)) := by
  intro g
  have q := stall.lex.1.post s₁ stall.cert away later
  have pane := stall.block.panel s q.copies f g
  have v := wnd.stack g
  have n := v.advance pane.toPacket
  rw [stall.block.union] at n
  refine ⟨w.driver K f g,Rack.source,Rack.probe,?_⟩
  rw [List.map_append]
  exact ((par.schedule s s₁ f g).protocol n).append ((panel_sub pane p).protocol v)

include fill proper arms v₀
theorem stopped_before (U₂ : List I) (p : Z'.Sublist Z)
    (a₀ : Z'.map Prod.fst = U₂.map (rowArm F j₀)) (s₂ : U₂ ⊆ U₁) (m : k₀ ∈ U₂) :
    Shut K owner f (w.sheet K f) w.vec w.label (w.R K f) (w.V K f)
      (J₁ ++ Net.inquire Z' w.ptr) k₀ := by
  obtain ⟨S,Y,v,d⟩ := wnd.front
  rw [← union_assoc] at v
  have q := stall.lex.1.post s₁ stall.cert away later
  have e := entry_before s s₁ wnd stall away later par p
  rw [a₀,Net.unstamped] at e
  refine e.shut s₁ d arms v ?_ (s.board v₀) s₂ m
  by_cases z : U = univ
  · have h₀ : T = ∅ := eq_empty_iff_forall_notMem.mpr fun i u =>
      disjoint_left.mp away (z.symm ▸ mem_univ i) u
    rw [h₀,(par.empty h₀).2.2]
    exact read_zero .. 
  exact (par.suite s₁).placement.readout s₁ (d.add s₁ q z away) v fill

end NR15.Root.Booth
