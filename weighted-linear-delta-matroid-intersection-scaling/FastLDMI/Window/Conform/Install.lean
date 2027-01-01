import FastLDMI.Window.Conform.Rebase

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Gliding
open Polar Arbor Tier Tier.Sectional
noncomputable section
namespace Conform
variable {V U K : Type} [Fintype V] [Fintype U] [DecidableEq V] [DecidableEq U] [Field K]
  {i j h k : V} {a b : U} {l t : ℤ} {p q r : V → ℤ} {f g : V → K}
  {A B X Z : Matrix V V K} {M N L : Polar.Change V K} {P : Tier.Book V K} {Y : Tier.Bin V K}
  {C D : V → Prop} {m d : V → V} {e : U → V} {x y : Store V K}

variable {z w : Store V K}

namespace Peel
variable (u : Peel P Y C h l f x z) (v : Splice C k l g y w)
  (jv : Mirror P Y z w A) (s : Fans C z.q h f w.q k g l A)
include u v jv

theorem divided : ∃ i, C i ∧ w.m i ≠ w.m k := by
  obtain ⟨M,L,r,-⟩ := u.valid
  obtain ⟨i,p,d⟩ := r.split
  by_cases a : w.m i = w.m k
  · exact ⟨h,u.left,fun c => d ((jv.labels _ _).mpr (a.trans c.symm))⟩
  exact ⟨i,p,a⟩

theorem regular : ¬ Tier.Pinned Y C k := by
  obtain ⟨M,L,-,r⟩ := u.valid
  exact (jv.cache u.closed r).separated (u.divided v jv)

theorem guarding (i : V) (t : ℤ)
    (a : Tier.Guard Y (clan x.m i) (x.m i) (x.nodes (x.m i)) t) :
    Tier.Guard Y (clan x.m i) (y.m i) (y.nodes (y.m i)) t := by
  by_cases p : C i
  · rw [u.area p,u.root p] at a
    obtain ⟨o,r,d⟩ := v.image
    obtain ⟨M,L,-,m⟩ := u.valid
    rw [u.area p,v.root p,r]
    exact Tier.Guard.of_below (d.clear (jv.cache u.closed m) (jv.clear u.closed (u.guard a)))
      (u.regular v jv) le_rfl
  rw [u.classes p,u.root_out p,u.names _ p] at a
  rw [u.classes p,v.root_out p,v.names _ p]
  exact jv.guard i t a

include s

theorem center (a : Stored P Y C h x.q M (x.nodes h)) :
    Stored P Y C k y.q (Polar.basis (turn A h f k g)*M) (y.nodes k) := by
  obtain ⟨L,b,n⟩ := u.low a
  obtain ⟨o,r,d⟩ := v.image
  have m := jv.cache u.closed n
  have q := branch b s (fun _ _ => rfl) (fun i _ => jv.parity i)
    v.shifted m.toSheet (u.divided v jv) (fun _ _ _ _ => by rw [jv.contact])
  rw [r]
  exact .fork (d.rebase q m (fun _ _ => rfl)) (d.cache m).stored

theorem retaining (i : V)
    (a : Stored P Y (clan x.m i) (x.m i) x.q M (x.nodes (x.m i))) :
    Stored P Y (clan x.m i) (y.m i) y.q (Polar.basis (turn A h f k g)*M)
      (y.nodes (y.m i)) := by
  by_cases p : C i
  · rw [u.area p,u.root p] at a
    rw [u.area p,v.root p]
    exact u.center v jv s a
  rw [u.classes p,u.root_out p,u.names _ p] at a
  rw [u.classes p,v.root_out p,v.names _ p]
  have t (j : V) (h : clan z.m i j) : ¬ C j := mt (u.closed h).mp p
  have n : Stored P Y (clan z.m i) (z.m i) z.q M (z.nodes (z.m i)) :=
    a.congr rfl ⟨fun _ d => (u.price _ (t _ d)).symm,fun _ _ _ _ => rfl⟩
  exact (jv.lift _ _ n).congr rfl
    ⟨fun _ d => v.price _ (t _ d),fun _ _ d _ => s.agree M _ _ (t _ d)⟩

theorem install : Mirror P Y x y (turn A h f k g) :=
  ⟨u.label_iff v.toSeam jv,v.stable,u.parity v.toSeam jv,u.toSeam.valid v.toSeam s,
    u.blocks jv s,u.transport v.toSeam jv s, fun i _ => u.retaining v jv s i,
    u.guarding v jv⟩

end Peel

end Conform

end
end FastLDMI.Gliding
