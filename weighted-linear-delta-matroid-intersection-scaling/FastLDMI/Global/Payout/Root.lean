import FastLDMI.Global.Payout.Follow

/-! # Beginning the payment argument from a physical tight support -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Payout
open Polar Bundle Arms Arbor Finder Badge Pulse Small Isle Spoke Clay Depot Slate Manual Seek Vault Windowed Strip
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

open Finder.Pressure Finder.Shadow
variable {α θ : Wave W}

def Covers (c₀ : Settings V W) (R₀ : Register V W K) (F₀ : Matrix W V K)
    (P : Input V K) (T : Store V K) (D : Finset V) :=
  ∀ A, Member univ T A → ¬ Leaf A → touched D A.scope →
    ∃ α, Burst c₀ R₀ F₀ P D A α

theorem Covers.none (c₀ : Settings V W) (R₀ : Register V W K) (F₀ : Matrix W V K)
    (P : Input V K) (T : Store V K) : Covers c₀ R₀ F₀ P T ∅ := by
  rintro A _ _ ⟨i,p,_⟩;exact (notMem_empty _ p).elim

theorem ordinary (u : Live P A) (f : ¬ Leaf A) (j : V) (p : j ∈ A.scope) :
    P.mate j ≠ j := by
  obtain ⟨C,h,q,t⟩ := A
  obtain ⟨_,x⟩ := u
  dsimp only at x
  cases x with
  | point | pair => exact (f trivial).elim
  | fork y => exact y.ordinary _ p

theorem inside_all (V : Type) [Fintype V] : inside (univ : Finset V) = All := by
  ext; simp [inside,All]

section
variable {T' I : Type} [Fintype T'] [DecidableEq T'] [Fintype I] [DecidableEq I]
  {c₀ : Settings (Axes T' I) W} {R₀ : Register (Axes T' I) W K}
  {F₀ : Matrix W (Axes T' I) K} {P : Chart T' I K}
  {T : Store (Axes T' I) K} {L : Matrix (Axes T' I) (Axes T' I) K}
  {d : Finset I} {t : Finset T'}

theorem Covers.pivot (g : Source c₀ (plant P))
    (w : Forest (plant P) (inside univ) T L) (m : Matched P T.q)
    (z : Mounted c₀ R₀ F₀ univ T) (y : P.tight t d) :
    Covers c₀ R₀ F₀ (plant P) T (axes t d) := by
  obtain ⟨X,_,r⟩ := assembled_all (fun _ => Small.source w.toSurface) z.2
  have a := Vault.children w.toSurface
    (fun i p => (r _ p).solved (child_real w.stored p) g.alt g.honest)
  have s := w.toSurface
  rw [inside_all] at a s
  rintro A ⟨i,b,u⟩ f v
  have k : ¬ Leaf (top univ T i) := fun e => f ((e.within u).symm ▸ e)
  have p : Live (plant P) (top univ T i) := ⟨_,child_real w.stored b⟩
  have e := (mem_sons.mp b).2
  let i' : Names T.m := ⟨i,mem_image.mpr ⟨_,mem_univ _,e⟩⟩
  obtain ⟨l,t₀⟩ := Signal.root_token s g.alt m a y i'
    (fun j h => ordinary p k j (mem_part.mpr ⟨mem_univ _,h⟩))
  have eq : inside (part univ T.m i) = region All T.m i := by rw [part_def,inside_all]
  change Signal.Token (plant P) (region All T.m i) i T.q L X (axes t d) l at t₀
  rw [← eq] at t₀
  have good := (r _ b).solved (child_real w.stored b) g.alt g.honest
  have face := s.faces i trivial
  rw [e,← eq] at face
  have ne : l ≠ i := fun h => (t₀.empty good (fun a _ p =>
    embedded g.alt g.honest face a p)).mp h (v.mono u.subset)
  have l₀ : Burst c₀ R₀ F₀ (plant P) (axes t d) (top univ T i)
      (Signal.signal c₀.d.owner X i l) :=
    ⟨_,_,r _ b,child_real w.stored b,l,t₀,ne,rfl⟩
  exact l₀.within g u v

end

end
end FastLDMI.Global.Payout
