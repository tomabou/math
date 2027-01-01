import FastLDMI.Window.Layering.List

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Tier Tier.Sectional Conform Foil Spool Stride
noncomputable section
namespace Layering
open Canopy MM
open Arms.Dag (steps)
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {i j h k r : V} {C H J D E : Finset V} {m σ : V → V} {owner : V → Option V} {q : V → ℤ}
  {l t : ℤ} {f g : V → K} {P : Book V K} {Y : Tier.Bin V K}
  {A B X Z : Matrix V V K} {M N L : Polar.Change V K}
  {x y z w o : Store V K} {v : Axis V} {n b e d : ℕ}
  {R T : V → Prop} {c : V → Twig V K} {p : Twig V K}
  {d₀ d₁ : Board V K} {order order' refs roots : List V}
def Due (m : V → V) (roots : List V) (i : V) := m i ∈ roots

def levels (m : V → V) (roots : List V) (d : ℕ) (i : V) :=
  if m i ∈ roots then d+1 else d

structure Work (Y : Tier.Bin V K) (R : V → Prop) (x : Store V K)
    (roots : List V) : Prop where
  nodup : roots.Nodup
  ample : ∀ i ∈ roots, Ample Y R x i
  closed : Closed x.m R

structure Next (P : Tier.Book V K) (Y : Tier.Bin V K) (R : V → Prop) (x z : Store V K)
    (roots : List V) (C : Finset V) (h : V) (l : ℤ) (f : V → K) : Prop where
  old : Work Y R x (h::roots)
  step : Peel P Y (· ∈ C) h l f x z

theorem Ample.gate (a : Ample Y R x h) (u : Skin P Y x) :
    ∃ l f o, Gate P Y (cut x.m h) h l f x o := by
  have v := eligible.mp a.2.2
  cases e : x.nodes h with
  | point | pair => simp [e,forked] at v
  | fork l f b c =>
    refine ⟨l,f,⟨b,c⟩,u,mem_cut.mpr rfl,fun _ => ?_,?_,e⟩
    · rw [mem_cut,a.1]
    rw [as_clan]; exact v.2

namespace Next
variable (a : Next P Y R x z roots C h l f)
include a

theorem active (i : V) (p : i ∈ C) : R i := by
  obtain ⟨e,v,-⟩ := a.old.ample h List.mem_cons_self
  exact (a.old.closed ((a.step.root p).trans e.symm)).mpr v

theorem separate (p : i ∈ roots) : i ∉ C := by
  intro t
  have w := (a.old.ample i (List.mem_cons_of_mem _ p)).1
  have m : i = h := w.symm.trans (a.step.root t)
  exact (List.nodup_cons.mp a.old.nodup).1 (m ▸ p)

theorem live (i : V) (p : i ∈ C) : Due x.m (h::roots) i := by
  unfold Due; rw [a.step.root p]; exact List.mem_cons_self

theorem past (i : V) (p : i ∈ C) : ¬ Due z.m roots i :=
  fun y => a.separate y ((a.step.closed (a.step.fixed i)).mpr p)

theorem away (p : i ∉ C) : Due x.m (h::roots) i ↔ Due z.m roots i := by
  rw [Due,Due,List.mem_cons,a.step.names _ p]
  exact or_iff_right fun t => p ((a.step.label _).mpr ((a.step.names _ p).trans t))

theorem forward (i : V) (y : Due z.m roots i) : Due x.m (h::roots) i ∧ i ∉ C := by
  have w : i ∉ C := fun t => a.past _ t y
  exact ⟨(a.away w).mpr y,w⟩

theorem reverse (i : V) (y : ¬Due x.m (h::roots) i) : ¬Due z.m roots i ∧ i ∉ C :=
  ⟨fun t => y (a.forward i t).1,fun t => y (a.live i t)⟩

theorem tail : Work Y R z roots := by
  refine ⟨(List.nodup_cons.mp a.old.nodup).2,?_,fun _ _ p => a.old.closed (a.step.aligned p)⟩
  intro i p
  have b := a.separate p
  have t := a.old.ample i (List.mem_cons_of_mem _ p)
  rw [Ample,a.step.classes b,a.step.names _ b,a.step.nodes _ b] at t
  exact t

end Next

end Layering

end
end FastLDMI.Gliding
