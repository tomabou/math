import FastLDMI.Tier.Plain
import FastLDMI.Tier.Seat

/-!
# Chargeless interpretation of an ordinary forest

The only new runtime data on entry are an empty directory. The
doubled matrices in the proof are implicit linear maps. The operation
at the start of the tail needs no multiplication or change of basis.
-/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier
open Polar Bundle Arbor
noncomputable section
variable {V U W I K : Type} [Field K] [Fintype V] [DecidableEq V]
  [Fintype U] [DecidableEq U] [Fintype I] [DecidableEq I]
  {C D : V → Prop} {e : U → V}
  {g : V → I} {L B : Matrix V V K} {A M : Polar.Change V K}

variable {P : Book V K} {x : Bed V K} {h i j : V}
  {k : U} {q r : V → ℤ} {f : V → K} {l : ℤ}
  {J : Finset U}

variable {p : V → ℤ} {v : V → K} {δ : ℤ} {N : Polar.Change V K} {t : Twig V K}

variable {Q : Input V K} {N₀ : Matrix V V K} {u : Store V K}

theorem plain_branch (b : Arbor.Branch Q C h q L l f x N₀)
    (alt : Alt Q.mat) (g : Glued Q C x N₀ A) (w : OnPart Q C L M) :
    Branch (plain Q) C h q M l f x A := by
  refine ⟨⟨b.positive,b.center,b.ordinary,b.parity,b.ready,b.prices,?_,?_⟩,
    g.sheet b.low alt,b.split,?_⟩
  · intro U _ _ e s
    rw [plain_tile w s]
    exact b.base s
  · intro U _ _ e s k d
    rw [plain_tile w s]
    exact b.top s k d
  intro U _ _ e s k d
  rw [w s,b.map s k d,fuse,Matrix.mul_assoc,g.assemble b.low s,
    screen,screen,← Matrix.mul_assoc,basis_mul]

theorem store_plain (alt : Alt Q.mat) (y : Arbor.Real Q C h q L t)
    (w : OnPart Q C L M) :
    Stored (plain Q) .empty C h q M t := by
  induction y generalizing M with
  | point g => exact .point (X := Q.mat) ⟨fun _ _ => rfl,fun _ _ => rfl,alt,w⟩ g
  | pair g => exact .pair (X := Q.mat) ⟨fun _ _ => rfl,fun _ _ => rfl,alt,w⟩ g
  | @fork C h q L l f x N₀ c b kids ih =>
    obtain ⟨A,u⟩ := glue Q C x N₀
    exact .fork (plain_branch b alt u w) (fun i p => ih i p (u.2 _))

theorem enter (a : Forest Q All u L) (sk : Alt Q.mat) :
    ∃ M, Cache (plain Q) .empty All u M ∧ slide u.B * M = screen L Q.mat := by
  obtain ⟨M,w⟩ := glue Q All u.toBed L
  refine ⟨M,⟨w.sheet a.toSurface sk,fun i p => store_plain sk (a.stored i p) (w.2 _)⟩,?_⟩
  have k := w.assemble a.toSurface (Span.all V)
  rw [block_id] at k
  exact k

def exposed (o : Finset I) : Record I := ⟨o,univ,0⟩

variable {T : Type} [Fintype T] [DecidableEq T]
  {S : Chart T I K} {b : I → ℤ} {o : Finset I}
  {Z : Store (Axes T I) K} {W : Matrix (Axes T I) (Axes T I) K}
  {B₀ : Mat (Axes T I) K}

theorem begin_tail (a : Forest (plant S) All Z W) (s : Matched S Z.q)
    (v : Alt S.mat) (sk : Alt B₀) (sgn : S.Signed b o)
    (p : Pivot B₀ (target S.live (exposed o)) S.mat) :
    ∃ M, Cache (plain (plant S)) .empty All Z M ∧
      Seat B₀ (exposed o) S.live S.price b (plain (plant S)) Z.toBed M := by
  obtain ⟨M,m,k⟩ := enter a v
  refine ⟨M,m,m.toSheet,?_,fun _ _ => trivial,by simp [plain,exposed],s,?_⟩
  · simp [plain,plant,ledger,show S.fee = _ from sgn,exposed]; rfl
  rw [k]
  exact Represents.of_screen sk v p (a.toSurface.unit (Span.all _))

end
end FastLDMI.Tier
