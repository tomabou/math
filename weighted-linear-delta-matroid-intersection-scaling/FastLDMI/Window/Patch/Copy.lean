import FastLDMI.Window.Canopy.Metric
import FastLDMI.Window.Total.Valid

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Tier Motion Conform Canopy
noncomputable section
namespace Patch
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {i j h k r : V} {E J t : Finset V} {m σ : V → V} {owner : V → Option V} {q : V → ℤ}
  {l u θ c : ℤ} {f g : V → K} {P : Book V K} {Y : Tier.Bin V K}
  {A B X Z : Matrix V V K} {M N L : Polar.Change V K}
  {x y z w o : Store V K} {v : Axis V} {n b e d : ℕ}
  {C R T : V → Prop} {a : V → Twig V K} {p p' : Twig V K}
  {D : Decision V K} {order : List V} {b₀ : Bed V K}

/-- A descriptor of an individual root may use a shared row, an
indirect pair table or a local contact snapshot. Only the entries
owned by this root are relevant. Descendants are shared literally. -/
inductive Copy (C : V → Prop) : Twig V K → Twig V K → Prop where
  | same (p) : Copy C p p
  | pair {A B J} (e : ∀ i j, C i → C j → B i j = A i j) :
      Copy C (.pair A J) (.pair B J)
  | fork {l f g a m q A B}
      (row : ∀ i, C i → g i = f i) (cells : ∀ i j, C i → C j → B i j = A i j) :
      Copy C (.fork l f ⟨m,q,A⟩ a) (.fork l g ⟨m,q,B⟩ a)

theorem sealed {P₀ : Book V K} {w : Disk V K}
    (z : Tier.Sealed P P₀ Y C h q M l f w N L) (e : ∀ i, C i → g i = f i) :
    Tier.Sealed P P₀ Y C h q M l g w N L := by
  refine ⟨⟨z.positive,z.center,z.ordinary,z.parity,⟨(e _ z.center).trans z.ready.1,?_⟩,
    z.prices,z.base,z.top⟩,z.old,?_,?_,z.owner,z.entry⟩
  · intro i p y; exact z.ready.2 _ p (by rwa [← e i p])
  · have a := z.held
    refine ⟨a.start,a.mate,a.payment,a.hidden,a.sparse,a.valid,?_⟩
    intro U _ _ l s j k p r
    rw [show g ∘ l = f ∘ l from funext fun i => e _ (s.mem i)]
    exact a.effect s j k p r
  intro i p y r
  exact z.room _ p y (by rwa [← e i p])

namespace Copy
variable (z₀ : Copy C p p')
include z₀

theorem stored (t : Stored P Y C h q M p) : Stored P Y C h q M p' := by
  cases z₀ with
  | same => exact t
  | pair e =>
    cases t with
    | pair a y =>
      exact .pair a ⟨y.two,y.ne,y.returnTo,y.parity,y.amount,
        fun i j v w => (y.read _ _ v w).trans (e i j v w).symm,y.unit,y.contact,y.price⟩
  | @fork l f g a m q A B r e =>
    cases t with
    | held b y => exact .held (sealed b r) y
    | fork b y =>
      have u : Lens C ⟨⟨m,q,A⟩,a⟩ ⟨⟨m,q,B⟩,a⟩ :=
        ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,e⟩
      exact .fork (u.rebase b ⟨b.low,y⟩ r) y

theorem guard (t : Tier.Guard Y C h p θ) : Tier.Guard Y C h p' θ := by
  cases z₀ with
  | same => exact t
  | pair => trivial
  | fork => exact t

theorem depth (i j : V) : Stability.depth i j p' = Stability.depth i j p := by
  cases z₀ <;> rfl

end Copy

end Patch

end
end FastLDMI.Gliding
