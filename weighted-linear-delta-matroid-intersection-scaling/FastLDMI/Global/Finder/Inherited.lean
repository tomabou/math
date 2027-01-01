import FastLDMI.Global.Finder.Lower

/-! # Preservation of one local solve at a physically renewed node -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Finder
open Polar Bundle Arms Arbor
noncomputable section

variable {V U G T I K J : Type} [Fintype V] [Fintype U] [Fintype G] [DecidableEq V]
    [DecidableEq U] [DecidableEq G] [Field K]
namespace Quiet
open Unroll Replay
variable {P Q : Input V K} {C : V → Prop} {h k : V} {e : U → V}
    {L M O N A : Matrix V V K} {D : Finset V} {x : Bed V K} {y : Store V K}
    {l : ℤ} {q r : V → ℤ} {f g : V → K} {τ σ : Twig V K} {i j : V}
    {X : Prop} {B Z Y : Stripe V K} {s : Event V K} {act : Replay.Action V K}

structure SameFan (C : V → Prop) (h k : V) (f g : V → K) (q r : V → ℤ)
    (O N : Matrix V V K) : Prop where
  low : Agrees C q r O N
  head : k = h
  row : ∀ i, C i → g i = f i

theorem SameFan.upper (j : SameFan C h k f g x.q y.q O N)
    (b : Branch P C h q L l f x O) (t : Clip.Renewal P C D h k l L N M y.q r g)
    (s : Span C e) : Agrees C q r L M := by
  obtain ⟨i,v⟩ := s.fill _ b.center
  have eq := t.map s i (v.trans j.head.symm)
  rw [j.low.matrix s,show g ∘ e = f ∘ e from funext fun i => j.row _ (s.mem i),← b.map s i v] at eq
  constructor
  · intro i w; rw [b.prices i w,t.prices i w,j.head,j.low.1 _ w]
  intro i u a z
  obtain ⟨i,rfl⟩ := s.fill i a
  obtain ⟨u,rfl⟩ := s.fill u z
  exact congrFun (congrFun eq i) u

theorem inherited (s : Span C e)
    (b : Branch P C h q L l f x O) (t : Clip.Renewal P C D h k l L N M y.q r g)
    (sw : Switch P Q D) (a : Stable P D) (a' : Stable Q D)
    (j : SameFan C h k f g x.q y.q O N) (p : ∀ i, C i → i ∉ D)
    (m : ∀ i, C i → y.m i = x.m i) {R : Polar.Change U K}
    (u : Table.Up (P.reserve e q L) (Q.reserve e r M) (partOf e D) R
      (Real Q C k r M (.fork l g y.toBed y.nodes)))
    (d : Preserves (r ∘ e) (q ∘ e) R) : Mirror C h k f g x y.toBed := by
  obtain ⟨i,v⟩ := s.fill _ b.center
  have z := v.trans j.head.symm
  have r₀ := u.finish d
  have r₁ := update_of_up s b.face sw p (j.upper b t s) b.ordinary u d
  cases r₀ with
  | @fork _ _ _ _ _ _ _ N₁ _ b' _ =>
    have safe := deflate b s v r₁ (stable_firm b.face s v sw.old a p)
      (stable_firm b'.face s z sw.new a' p)
    have w := congrArg (fun Z => (fan i (g ∘ e))⁻¹ * Z)
      ((b'.map s i z).symm.trans (t.map s i z))
    dsimp only at w
    rw [← Matrix.mul_assoc,nonsing_inv_mul _ (fan_unit (t.row b s z).unit),Matrix.one_mul,
       ← Matrix.mul_assoc,nonsing_inv_mul _ (fan_unit (t.row b s z).unit),Matrix.one_mul] at w
    refine ⟨j.head,m,j.low.1,j.row,strict_contact b.low b'.low s ⟨j.low.1,?_⟩ m safe⟩
    intro x z h t
    obtain ⟨x,rfl⟩ := s.fill x h
    obtain ⟨z,rfl⟩ := s.fill z t
    exact (congrFun (congrFun w x) z).trans (j.low.2 _ _ h t)

end Quiet

end
end FastLDMI.Global.Finder
