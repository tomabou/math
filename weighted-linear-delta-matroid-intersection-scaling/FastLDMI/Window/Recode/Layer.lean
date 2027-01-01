import FastLDMI.Window.Recode.Index

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Gliding
open Polar Arbor Motion
noncomputable section
namespace Recode
open Tier (Book Bin Cache)
open Tier.Sectional (Closed)
open Conform Canopy Patch Transit
open MM (Result)
open Arms.Dag (steps)

open Distance Numeric Numeric.Dispatch Ferry

variable {V U E K : Type} [Fintype V] [Fintype U] [Fintype E]
  [DecidableEq V] [DecidableEq U] [DecidableEq E] [Field K]
  {C : V → Prop} {D : U → Prop} {e : U → V} {g : V → U} {j : E → U}
  {P : Input V K} {Q : Input U K} {L M R J : Matrix V V K} {h i : V}
  {f : V → K} {q : V → ℤ} {l : ℤ} {b : Bed V K} {x : Store V K}
  {a : V → Twig V K} {t : Twig V K} {n : ℕ}

namespace Index
variable (r : Index C D P Q e g)
include r

theorem child (t : Surface P C b L) {i} (w : D i) :
    Index (region C b.m (b.m (e i))) (region D (bed e g b).m ((bed e g b).m i))
      P Q e g := by
  refine ⟨fun j k => ⟨r.here _ k.1,(r.injective (t.internal (r.here _ k.1))
    (t.internal (r.here _ w))).mp k.2⟩,fun j k => ⟨r.there _ k.1,?_⟩,
    fun _ h => r.left _ h.1,fun _ h => r.right _ h.1,
    fun _ h => ⟨r.whole _ h.1,(t.same h.1).trans h.2⟩,
    fun _ h => r.mate _ h.1,fun _ h => r.pay _ h.1,fun _ _ h k => r.mat _ _ h.1 k.1⟩
  change g (b.m (e (g j))) = g (b.m (e i))
  rw [r.left _ k.1,k.2]

theorem surface (t : Surface P C b L) (sk : Alt Q.mat)
    (children : ∀ i, D i →
      Arbor.Real Q (region D (bed e g b).m ((bed e g b).m i))
        ((bed e g b).m i) (b.q ∘ e) (L.submatrix e e)
        (twig e g (a (e ((bed e g b).m i))))) :
    Surface Q D (bed e g b) (L.submatrix e e) := by
  refine ⟨?_,fun i w => (children i w).face sk,
    fun i j w h n => congrArg g (t.block _ _ (r.here _ w) (r.here _ h) n),
    fun i j w h => t.price _ _ (r.here _ w) (r.here _ h),?_⟩
  · intro i w
    change g (b.m (e (g (b.m (e i))))) = g (b.m (e i))
    rw [r.left _ (t.internal (r.here _ w)),t.fixed _ (r.here _ w)]
  intro A _ _ p s
  change (b.B.submatrix e e).submatrix p p =
    Polar.exterior (g ∘ b.m ∘ e ∘ p) _ _
  rw [Matrix.submatrix_submatrix,t.contact (r.span s),Matrix.submatrix_submatrix,r.area s]
  ext i j
  simp only [Polar.exterior,Matrix.of_apply,Function.comp_apply,
    r.injective (t.internal (r.here _ (s.mem i))) (t.internal (r.here _ (s.mem j)))]

theorem point (t : OrdinaryPoint P C h L) :
    OrdinaryPoint Q D (g h) (L.submatrix e e) := by
  refine ⟨?_,by rw [r.partner t.member,t.fixed],?_⟩
  · intro j
    refine ⟨fun x => ?_,fun y => y.symm ▸ r.there _ t.member⟩
    rw [←(t.singleton _).mp (r.here _ x),r.right _ x]
  rw [Matrix.submatrix_apply,r.left _ t.member,t.read]

theorem pair (t : Pair P C h q L R J) :
    Pair Q D (g h) (q ∘ e) (L.submatrix e e) (R.submatrix e e) (J.submatrix e e) := by
  have b := r.whole _ t.hub
  refine ⟨?_,by rw [r.partner t.hub];exact mt (r.injective t.hub b).mp t.ne,
    by rw [r.partner t.hub,r.partner b,t.returnTo],?_,?_,
    fun i j w h => t.read _ _ (r.here _ w) (r.here _ h),?_,?_,
    fun i j w h => t.price _ _ (r.here _ w) (r.here _ h)⟩
  · intro i; rw [r.partner t.hub]
    refine ⟨fun x => ?_,fun y => ?_⟩
    · rcases (t.two _).mp (r.here _ x) with p|p
      · exact Or.inl ((r.right _ x).symm.trans (congrArg _ p))
      exact Or.inr ((r.right _ x).symm.trans (congrArg _ p))
    rcases y with rfl|rfl
    · exact r.there _ t.hub
    exact r.there _ b
  · simp [r.partner t.hub,r.left _ t.hub,r.left _ b,t.parity]
  · rw [r.partner t.hub,r.pay _ (r.there _ t.hub),r.pay _ (r.there _ b)]
    simp [r.left _ t.hub,r.left _ b,t.amount]
  · intro A _ _ p s;rw [Matrix.submatrix_submatrix];exact t.unit (r.span s)
  intro A _ _ p s
  rw [Matrix.submatrix_submatrix,Matrix.submatrix_submatrix,r.area s]
  exact t.contact (r.span s)

end Index

end Recode

end
end FastLDMI.Gliding
