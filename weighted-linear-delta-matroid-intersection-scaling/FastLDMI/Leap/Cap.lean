import FastLDMI.Leap.Trace

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Leap
open Arbor Polar Motion Isle Stability Rise
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {C : Finset V} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {d : Decision V K} {b : Bed V K} {a : V → Twig V K} {u : ℤ} {m : V → V}

variable {D : Store V K} {g : V → K} {X Y : Matrix V V K}
  {r : Report V K} {k : ℤ}

structure Gate (e : U → V) (C : Finset V) (P Q : Input V K) (D : Store V K)
    (h : V) (g : V → K) (M : Matrix V V K) : Prop where
  cover : Span (inside C) e
  amend : Raise P Q (inside C)
  old : Forest P (inside C) D M
  branch : ∃ q L l, Branch P (inside C) h q L l g D.toBed M

structure From (e : U → V) (C : Finset V) (P Q : Input V K) (D : Store V K)
    (h : V) (g : V → K) (M : Matrix V V K) (x : Store V K) (X : Matrix V V K)
    (p : ℤ) (f : V → K) (k : ℤ) : Prop where
  reached : Climbing e (inside C) P Q D x M X h g k
  price : p = D.q h + k
  signal : f ∘ e = Source e g M X
  bound : ∀ i ∈ C, D.m i ≠ D.m h → joint x i h ≤ min k (increase P Q e+1)

namespace From
variable (z : Gate e C P Q D h g M)
  (s : From e C P Q D h g M x X p f k)
include z s

theorem limit : k ≤ 2*increase P Q e + 1 := by
  obtain ⟨q,L,l,b⟩ := z.branch
  rcases s.reached.time.eq_or_lt with t|t
  · have := z.amend.nonneg z.cover; omega
  apply length_limit z.cover z.amend z.old b s.reached t
  exact fun i a r => (s.bound i a r).trans (min_le_right ..)

theorem advance {a : Grove.Code.Result V K} (x0 : Scene Q C x X)
    (d : Grove.Code.Done Q C x X p f a)
    (f0 : Whole C x → Meter.Shift C x a.store 0) :
    From e C P Q D h g M a.store (Grove.basis C Q.mate x a.climb 1 X) (p+1) a.signal (k+1) := by
  have r := d.pass
  rw [s.price] at r
  obtain ⟨c,y⟩ := Pass.climbing s.reached z.cover s.signal (by decide : (0:ℤ) ≤ 1) r
  refine ⟨c,by rw [s.price,add_assoc],y,?_⟩
  obtain ⟨q,L,l,b⟩ := z.branch
  intro i w o
  have e₀ : h ∈ C := b.center
  have d₀ := s.bound i w o
  have a₀ : Meter.Shift C x a.store 1 := by
    rw [d.eqn]; exact (Meter.shift_clean x0 d.found).mono (subset_univ _)
  have m := a₀ i w h e₀
  by_cases t : increase P Q e < k
  · have y : Whole C x :=
      fun _ j _ n => Climbing.one z.amend z.cover b z.old s.reached t j n
    have := f0 y i w h e₀
    omega
  omega
end From

theorem Trace.cycles (w : Trace Q C h x X p f u r Y) (z : Gate e C P Q D h g M)
    (s : From e C P Q D h g M x X p f k) :
    k + r.log.length ≤ 2*increase P Q e + 2 := by
  induction w generalizing k with
  | nil => simp only [stop,List.length_nil,Nat.cast_zero]; have := s.limit z; omega
  | endRun => simp only [after,List.length_cons,List.length_nil]; have := s.limit z; omega
  | tick x0 _ d f0 _ ih =>
    have := ih (s.advance z x0 d f0)
    simp only [enter,List.length_cons,Nat.cast_add,Nat.cast_one]
    omega


end
end FastLDMI.Leap
