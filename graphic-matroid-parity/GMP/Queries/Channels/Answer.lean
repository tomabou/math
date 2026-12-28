import GMP.Queries.Channels.Profile

/-!
# Channel selection and corrections on surviving rows
-/

namespace GMP.Queries.Channels

open Anchor (Item Entry Guide Tuple Request tokens Within)
open Keys (Bit)

variable {R : Type} {c L h d b : ℕ} {P : Item R → Prop} {f : ℕ → Bit}
  {g : Guide R d} {r : R → Bit} {x : Item R} {y : Request b} {j : Tuple (d+1)}
  {t : R → List ℕ}

structure Small (h b : ℕ) (y : Request b) : Prop where
  channel : y.1 < 2^h
  values : Within b y.2 (2^h)

theorem exact (a : Small h b y) (m : x.1 < 2^h) (n : Within (d+1) j (2^h))
    (r : R → Bit)
    (ok : x.1 = y.1 → contacts (tokens (d+1) j) (tokens b y.2) = r x.2) :
    Anchor.score (d+1) b h (x,j) y = Only y.1 r x := by
  rw [Anchor.score_eq m a.channel n a.values,Only]
  split
  · exact ok (by assumption)
  · rfl

structure Recall (g : Guide R d) (P : Item R → Prop) (h c : ℕ) (t : R → List ℕ) : Prop where
  channel : ∀ u, g.seed u → P u.2.1 → u.2.1.1 < 2^h
  values : ∀ u, g.seed u → P u.2.1 → Within (d+1) u.2.2 g.L
  bound : g.L ≤ 2^h
  origin : ∀ u, g.seed u → P u.2.1 → u.2.1.1 = c → tokens (d+1) u.2.2 = t u.2.1.2

theorem Lift.answers (a : Small h b y) (s : Recall g P h y.1 t)
    (l : Lift g.cuts y.1 g.L t (tokens b y.2) P r) :
    g.answers P (Only y.1 r) (fun e => Anchor.score (d+1) b h e y) := by
  obtain ⟨f,flat,act⟩ := l
  intro z permitted
  refine ⟨endValue f y.1,?_,?_⟩
  · intro u hu i
    have j := permitted _ hu
    have ok : Within (d+1) u.2.2 (2^h) :=
      fun x m => (s.values _ j i x m).trans_le s.bound
    dsimp only
    rw [Anchor.score_eq (s.channel _ j i) a.channel ok a.values,Only]
    split
    · next e =>
        have h' := i
        change P (u.2.1.1,u.2.1.2) at h'
        rw [e] at h'
        rw [act _ h',← s.origin u j i e,endSum _ e,add_assoc]
        rfl
    · next e => simp [endValue,e]
  · intro u hu i v hv j b e eq
    exact flat.agree eq (s.values _ (permitted _ hu) i) (s.values _ (permitted _ hv) j)

end GMP.Queries.Channels
