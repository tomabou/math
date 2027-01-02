import NR15.Root.HollowWedge

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Hollow
open NR53 NR15.Run Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
variable {F I O J : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I] [Fintype J]
    [Fintype O] {K B : Matrix I I F} {S T U Q R : Finset I}
    {f g h x y a b p z : I → F} {r : F} {i k : I}
    {v : J → I → F} {u : O → I → F} {d : J → F} {H : Matrix O J F}

variable {E : J → Finset I} {s : J → I → F}

variable {owner : I → I}

theorem kept (a : Alt K) (b : Alt B) (w : End T f p)
    (z : ∀ x y, Unseen T f x → Unseen T f y → link B x y = link K x y)
    (l : Filled K owner T f)
    (d : ∀ U, Live owner T U → Flat K U ∧ ¬Nonsingular B U)
    (m : On T x) (n : On T y) : link B x y = link K x y := by
  let g := emits B p - emits K p
  have k (U) (h : Live owner T U) : ¬Hit K U f g := by
    intro r
    exact (d U h).2 (wedge a (d _ h).1 r fun _ _ u v =>
      difference a b w z (u.mono h.1) (v.mono h.1))
  have t {x} (h : On T x) : g ⬝ᵥ x = (f ⬝ᵥ x)*(g ⬝ᵥ p) := by
    have q := l g k _ (w.correction h)
    rwa [dotProduct_sub,dotProduct_smul,smul_eq_mul,sub_eq_zero] at q
  apply sub_eq_zero.mp
  rw [difference a b w z m n]
  change Flag.det f g x y = 0
  rw [Flag.det,t m,t n]
  ring

theorem Screen.kept (c : Screen K Q B S E s u v H)
    (q : T ⊆ S) (w : End T f p)
    (a : ∀ y, Unseen T f y → Clear K Q u y)
    (l : Filled K owner T f) (d : ∀ U, Live owner T U → Flat K U ∧ ¬Nonsingular B U)
    (m : On T x) (n : On T y) : link B x y = link K x y :=
  Hollow.kept c.step.prior c.step.post w
    (fun _ _ g h => c.same (h.1.mono q) (g.1.mono q) (a _ h) (c.mute (a _ g))) l d m n

end NR15.Root.Hollow
