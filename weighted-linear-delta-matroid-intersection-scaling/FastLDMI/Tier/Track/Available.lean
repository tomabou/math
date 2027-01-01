import FastLDMI.Tier.Track.PriceCell
import FastLDMI.Tier.Flux.Owners

/-! # The old physical inputs remain available throughout the staged query -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Track
open Polar Bundle
noncomputable section

variable {V I K : Type} [DecidableEq V] [Fintype V] [DecidableEq I] [Fintype I] [Field K]
    {P R : Rep V K} {u : Polar.H V → K} {v r : V → K} {h i j : V}
    {J D : Finset V} {T S : Polar.Table V K} {A : Polar.Change V K} {k : V} {l : ℤ}
    {q p : V → ℤ} {B : Matrix V V K} {f : V → K} {g : V → I}

open Arbor Traverse Sectional
variable {W : Type} [Fintype W] [DecidableEq W] {ρ : W → V}
    {E G E₀ : Book V K} {N N₀ H₀ L : Polar.Change V K} {Y Z : Bin V K}
    {o b o₀ : W} {x y : Traverse.State V K} {s : Traverse.Entry V K}
    {a t m₀ : ℕ} {e : V ≃ Fin m₀} {F : Stream.Jobs V K a}
    {policy : Policy} {z : Route.Locus policy F}
    {α β : Fin a} {d₀ : t ≤ a} {θ : V → V}


variable {C : Finset V} {c : V → Prop} {w : V → ℤ} {m : V → V}
    {u u' : Store V K} {j₀ : Twig V K} {x₀ : Bed V K}


variable {σ : Rewrite.Selection V K}
    {a₀ : Axis V} {T₀ : Finset (Fin m₀)} {X : Stream.Square K m₀ a}
    {v₀ : Reform.Archive K a m₀} {R₀ : Matrix (Fin a) (Fin m₀) K}

def Available (σ : Rewrite.Selection V K) (x : Traverse.State V K) :=
  ∀ i, ∃ P A, Rewrite.Fits σ (Rewrite.cell x i) P ∧
    Stored P x.bank (Rewrite.cell x i) (x.m i) x.q A (x.nodes (x.m i))

namespace Available

theorem root (s : Rewrite.Fits σ All G) (a : Cache G Y All u N) :
    Available σ (beginFrom u Y) := by
  intro i
  refine ⟨G,N,s.sub (fun _ _ => trivial),?_⟩
  have n : Rewrite.cell (beginFrom u Y) i = region All u.m (u.m i) := by
    ext j; exact (and_iff_right trivial).symm
  rw [n]
  exact a.stored i trivial

theorem previous (e : V ≃ Fin m₀)
    (b : Available σ (z.stage (α.val+1))) : Available σ (z.stage α.val) := by
  intro i
  obtain ⟨P,A,f,w⟩ := b i
  by_cases v : Rewrite.area z α i
  · rw [Rewrite.fixed_area z α v] at f w
    rw [show (z.stage (α.val+1)).m i = (F α).item.hub from v] at w
    obtain ⟨Q,M,g,t,r⟩ := Rewrite.Origin.load e (z.step α) w
    exact ⟨_,_,(f.congr r.mate r.pay).sub
      (fun _ y => (Rewrite.next_closed z α y).mpr v), r.children i v⟩
  exact ⟨_,_,by rw [Rewrite.keep_eq z α v] at f; exact f,Rewrite.retain_old (z.step α) v w⟩

theorem stage (e : V ≃ Fin m₀) (b : Available σ (z.stage a)) (d : t ≤ a) :
    Available σ (z.stage t) := by
  induction d using Nat.decreasingInduction with
  | self => exact b
  | of_succ j h ih => exact previous (z:=z) (α:=⟨j,h⟩) e ih

theorem active (e : V ≃ Fin m₀) (b : Available σ (z.stage a)) (α : Fin a) :
    ∃ P A, Rewrite.Fits σ (Rewrite.area z α) P ∧
      Stored P (z.stage (α.val+1)).bank (Rewrite.area z α) (F α).item.hub
        (z.stage (α.val+1)).q A ((z.stage (α.val+1)).nodes (F α).item.hub) := by
  have w := z.step α
  have n := (w.scope _).mp w.good.hub
  obtain ⟨P,A,f,h⟩ := stage (z:=z) e b α.isLt (F α).item.hub
  rw [Rewrite.fixed_area z α n] at f h
  rw [n] at h
  exact ⟨_,_,f,h⟩

end Available

theorem merge (z : Route.Locus policy F) (α : Fin a) :
    Merge (z.stage α.val).m (z.stage (α.val+1)).m (F α).item.scope (F α).item.hub := by
  have g := z.step α
  obtain ⟨i,j,b,t,d⟩ := Install.split_step g
  exact ⟨z.fixed _,g.scope,fun _ n => (g.outside n).1,fun _ _ => g.finer,
    ⟨i,(g.scope _).mpr b,j,(g.scope _).mpr t,d⟩⟩

theorem merge_new (r : Replay.Run z a₀ e B X T₀ v₀ R₀)
    (g : Rewrite.Marked z e T₀ v₀ α.val u) :
    Merge u.m (Rewrite.splice e F v₀ α u).m (F α).item.scope (Rewrite.center e v₀ α) := by
  have t := Rewrite.Live.marked r g
  have s := z.step α
  obtain ⟨i,j,b,y,d⟩ := Install.split_step s
  refine ⟨g.fixed,?_,fun _ n => (Rewrite.Live.outside_labels r α u
    (mt (Rewrite.area_scope ..).mp n)).symm,
    fun _ _ h => t.iff.mpr (s.finer (g.iff.mp h)),
    ⟨i,(s.scope _).mpr b,j,(s.scope _).mpr y,mt g.iff.mp d⟩⟩
  intro l
  rw [← Rewrite.area_scope]
  refine ⟨Rewrite.Live.inside_labels r _ _ ,fun h => ?_⟩
  have k := Rewrite.Live.inside r α
  exact (Rewrite.scope_closed z α (t.iff.mp
    ((Rewrite.Live.inside_labels r _ u k).trans h.symm))).mp k


end
end FastLDMI.Tier.Track
