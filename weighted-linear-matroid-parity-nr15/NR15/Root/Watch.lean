import NR15.Root.Booths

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

/-- Prior prefix transferred to both semantic probes and the trial register. -/
structure Watch (w : Rack I F) (K : Matrix I I F) (owner : I → I)
    (ρ : I → ℕ) (f : I → F) (a : ℕ) (T : Finset I)
    (Z₀ : Net.Deck I F) (H : PathList I F) : Prop where
  seen : Scanned w K f a H
  front : ∃ S Y₁, S ∪ T = univ ∧ Front K owner ρ S T Y₁ (Z₀.map Prod.fst) H
  stack : ∀ g : I → F, Net.StackOK (w.V K f) (w.columns K f g) (w.driver K f g)
    w.label (range a) Z₀

variable (w₀ : Watch w K owner ρ f a T Z₀ H)
include s
theorem watch_empty :
    Watch w K owner ρ f 2 univ (Net.base I F) [] := by
  refine ⟨start ..,⟨∅,_,empty_union _,Front.initial ..⟩,fun g => ?_⟩
  rw [range_two]
  exact Net.initial (fun m => (by decide : ¬1 < 0) (s.bounded _ (s.pegs m)).1)
    (fun m => (s.bounded _ (s.pegs m)).1.false) s.fst s.snd

include s₁ fill
theorem watch_next (v : Watch w K owner ρ f a (l₀.axes ∪ T) Z₀ H)
    (d : Stall w K owner ρ a b l₀ Q₁ Z)
    (l : Later K l₀.W T) (p : Disjoint l₀.axes T) (u : T.Nonempty) :
    Watch w K owner ρ f b T (Net.batch K Z₀ Z)
      (H ++ traces K (Z.map Prod.fst)) := by
  obtain ⟨S,Y,c,y⟩ := v.front
  have r : l₀.axes ≠ univ := by
    obtain ⟨i,m⟩ := u
    exact fun e => disjoint_left.mp p (e.symm ▸ mem_univ i) m
  have q := d.lex.1.post s₁ d.cert p l
  refine ⟨v.seen.next s d.block s₁ fill y q p r,⟨S ∪ l₀.axes,pairs (·++·) Y (passes K Q₁),
    by rwa [union_assoc],?_⟩,fun g => ?_⟩
  · rw [Net.unstamped]
    exact y.add s₁ q r p
  rw [← d.block.union]
  exact (v.stack g).advance (d.block.panel s q.copies f g).toPacket

end NR15.Root.Booth
