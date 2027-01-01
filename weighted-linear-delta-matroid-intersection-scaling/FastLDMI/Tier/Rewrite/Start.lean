import FastLDMI.Tier.Rewrite.Twigs
import FastLDMI.Tier.Rewrite.Contact

/-! # Starting a replay from an exposed cut -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Rewrite
open Polar Arbor Sectional
noncomputable section
variable {V U I K : Type} [DecidableEq V] [Fintype V] [Field K]
  [DecidableEq U] [Fintype U] [DecidableEq I] [Fintype I]
  {C E : V → Prop} {a : U → V} {f : V → K} {l t : ℤ}
  {i j b : V} {h₀ h₁ h₂ : U} {u : Store V K} {x : Bed V K}
  {P Q P₀ : Book V K} {M N A : Polar.Change V K} {Y Z : Bin V K}
  {o o' p q w : V → ℤ} {L B J : Matrix V V K} {c : V → Twig V K} {y : Twig V K}
  {J₀ : Finset U} {D : Finset V}

variable {S : Selection V K}

open Traverse Replay MM MM.Schur
variable {m k j₀ : ℕ} {e : V ≃ Fin m} {r : Axis V}
  {F : Stream.Jobs V K k} {α : Fin k} {T : Finset (Fin m)}
  {X : Stream.Square K m k} {R : Rect K k m} {v : Reform.Archive K k m}
  {policy : Policy} {z : Route.Locus policy F} {d : j₀ ≤ k}

variable {θ : V → V} {u₀ : Store V K}


def selection (P : Book V K) (x : Traverse.State V K) (D : Finset V) : Selection V K :=
  ⟨P,physical x D,x.q⟩

def Unmarked (P : Book V K) (x : Traverse.State V K) :=
  ∀ i, folded (x.nodes (x.m i)) → ¬P.visible i

variable [DecidableEq K]

def launch (r : Axis V) (mate : V → V) (x : Traverse.State V K) (e : V ≃ Fin m)
    (v : Reform.Archive K k m) (D : Finset V) (θ : V → V) : Store V K where
  m := θ ∘ x.m
  q := flipPrice x.q D
  B := boundary e v (θ ∘ x.m)
  nodes := leaves mate D x (incoming e v) (held r x θ (incoming e v))

def rebuild (r : Axis V) (mate : V → V) (x : Traverse.State V K) (e : V ≃ Fin m)
    (F : Stream.Jobs V K k) (v : Reform.Archive K k m) (D : Finset V) (θ : V → V) :=
  replay e F v (launch r mate x e v D θ) k le_rfl

namespace Live
variable (h : Replay.Run z r e B X T v R)
include h

theorem start (n : z.contact = Route.roots (z.stage 0))
    (a : Choice (z.stage 0) (pull e T) θ) (y : Unmarked Q (z.stage 0)) :
    Playback z e T v 0 (Nat.zero_le _) (selection Q (z.stage 0) (pull e T))
      (bin r (z.stage 0) θ (incoming e v))
      (launch r Q.mate (z.stage 0) e v (pull e T) θ) := by
  refine ⟨⟨fun i => a.within _ (z.fixed 0 i),fun i j t => congrArg θ t,
    (start_price ..).symm,rfl⟩,?_⟩
  intro i P M g w
  have b := boundary h i n g M
  rw [start_price] at b
  exact twigs r b a (z.fixed 0 i) rfl rfl y (incoming_alt h) w

theorem all (n : z.contact = Route.roots (z.stage 0))
    (a : Choice (z.stage 0) (pull e T) θ) (y : Unmarked Q (z.stage 0)) :
    Playback z e T v k le_rfl (selection Q (z.stage 0) (pull e T))
      (bin r (z.stage 0) θ (incoming e v))
      (rebuild r Q.mate (z.stage 0) e F v (pull e T) θ) :=
  plays h (start h n a y) _

theorem done (n : z.contact = Route.roots (z.stage 0))
    (a : Choice (z.stage 0) (pull e T) θ) (y : Unmarked Q (z.stage 0))
    (f : z.stage k = beginFrom u₀ Z)
    (p : Fits (selection Q (z.stage 0) (pull e T)) All P) (c : Cache P Z All u₀ M) :
    ∃ o, Outcome (selection Q (z.stage 0) (pull e T)) P
      (bin r (z.stage 0) θ (incoming e v))
      (rebuild r Q.mate (z.stage 0) e F v (pull e T) θ)
      (convert (transport z e T v k le_rfl) M (physical (z.stage 0) (pull e T))) o :=
  conclude h (all h n a y) f p c


end Live

end
end FastLDMI.Tier.Rewrite
