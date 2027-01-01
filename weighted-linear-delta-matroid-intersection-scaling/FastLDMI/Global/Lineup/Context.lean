import FastLDMI.Global.Lineup.Act

/-! # The information needed at each block boundary -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Lineup
open Polar Bundle Arms Arbor Finder Badge Pulse Small Isle Spoke Clay Depot Slate Manual Seek Vault Windowed Strip Payout Passage
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P Q : Input V K} {T T' : Store V K} {B L M : Matrix V V K} {q r : V → ℤ} {x y : Bed V K}
    {C D E : Finset V} {N H R γ β : ℕ} {h i j g : V} {e : U → V}
    {φ ψ : V → K} {l : ℤ} {ω : Axis W} {v : Axis V} {m : V → V}
    {X Y : Info V K} {a : V → Twig V K} {t t' : Twig V K} {u n k : ℕ}
    {d : Depot.Grid V W} {p : Plan V W K}

    {S : Script V W K} {z : V → Script V W K} {j₀ : V} {A B₁ A₁ A₂ : Node V K} {a' : V → Twig V K}
    {s : List V} {b : Entry V W K}

    {Y' : Matrix V V K} {w : Book V K} {c : Entry V W K}

    {keep : Mask V} {l' : ℤ} {F F' J J' : Matrix V V K}

open Delivery
variable {R₀ R₁ : Register V W K} {F₀ F₁ : Matrix W V K} {r₀ : W}
    {cell : Spoke.Cell V K} {gift : Gift V W K} {Z : Info V K} {buckets : Finset ℕ}
    {G : Depot.Grid V W} {pool : List W}

variable {c₀ : Settings V W}

variable {S₁ S₂ : Script V W K} {R₂ : Register V W K} {F₂ : Matrix W V K}

variable {phase : Bool} {solver : Solver K}

variable {left right mid : Option (Node V K)} {blocks : List (Script V W K)} {δ : ℕ}

variable {stream : Feed.Stream (Plan V W K) W K}
variable {q₀ : Device V W} {U₀ Z₀ : Matrix W W K}
variable {R₃ : Register V W K} {F₃ : Matrix W V K}

structure Context (q₀ : Device V W) (R₀ : Register V W K) (P : Input V K)
    (keep : Mask V) (R : ℕ) (S : Script V W K) : Prop where
  run : Runnable q₀.c S
  live : ∀ b ∈ S, Live P b.toNode
  saved : ∀ b ∈ S, ∃ F X, Held q₀.c R₀ F b.toNode X
  height : ∀ b ∈ S, depth b.toNode ≤ R*q₀.base
  closed : ∀ b ∈ S, ClosedUnder keep b.toNode

theorem context (a : Whole q₀.c.v q₀.c.γ q₀.c.d C T S)
    (w : Forest P (inside C) T L) (m : Mounted q₀.c R₀ F₀ C T)
    (t : Meter.Cap N C T H) (h : H+N ≤ R*q₀.base)
    (g : Cascade keep C T) : Context q₀ R₀ P keep R S :=
  ⟨plans a,fun _ p => (a.locate p).2.live w,
    fun _ p => ⟨_,Passage.stored m (a.locate p).2⟩,
    fun _ p => (depth_bound w t (a.locate p).2).trans h,
    fun _ p => g.closed (a.locate p).2⟩

theorem Context.within (x : Context q₀ R₀ P keep R S) (s : S₁ ⊆ S) :
    Context q₀ R₀ P keep R S₁ :=
  ⟨fun _ t => x.run _ (s t),fun _ t => x.live _ (s t),
    fun _ t => x.saved _ (s t),fun _ t => x.height _ (s t),fun _ t => x.closed _ (s t)⟩

theorem Sync.within (x : Sync phase R₀ R₁ S) (s : S₁ ⊆ S) :
    Sync phase R₀ R₁ S₁ := by
  cases phase
  · exact x
  exact fun _ p => x _ (s p)

theorem Sync.next (x : Sync phase R₀ R₁ (S++S₁))
    (w : Sweep phase q₀.c q₀.ω solver P keep S R₁ F₁ R₂ F₂)
    (g : (keys (S++S₁)).Nodup) : Sync phase R₀ R₂ S₁ := by
  cases phase
  · exact (show R₀ = R₁ from x).trans w.constant.symm
  intro b p
  have y : b.toNode.key ∉ keys S := by
    rw [keys,List.map_append,List.nodup_append] at g
    exact fun t => g.2.2 _ t _ (List.mem_map.mpr ⟨_,p,rfl⟩) rfl
  exact (w.same y).trans (x _ (List.mem_append_right _ p))

theorem Sweep_prefix (z : Sweep phase q₀.c q₀.ω solver P keep (S++S₁) R₀ F₀ R₁ F₁)
    (u : AllHeld keep S₁) :
    Sweep phase q₀.c q₀.ω solver P keep S R₀ F₀ R₁ F₁ := by
  obtain ⟨_,_,a,s⟩ := z.split
  obtain ⟨rfl,rfl⟩ := s.skipped u
  exact a

end
end FastLDMI.Global.Lineup
