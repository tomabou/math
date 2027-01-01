import FastLDMI.Window.Award

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Star Scan Polar Bundle Arbor Motion
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K]
  [Fintype U] [DecidableEq U] {h i j k : V} {B : Matrix V V K}
  {L M : Polar.Change V K} {P : Tier.Book V K} {Y : Tier.Bin V K} {θ : ℤ} {x y : Store V K} {d : Decision V K}
  {u : ℤ} {f g : V → K} {t : Finset V} {z : Trace (H V)}

open Port
variable {i j : H V} {A : Finset (H V)} {T : H V → Finset (H V)}

theorem Award.owned (d : Award x t z i A) (w : Arrival x t)
    (p : z.Ordered (display x t)) (v : z.on i) (a : j ∈ A) :
    (display x t).hub j = (display x t).hub i := by
  cases d with
  | stay =>
    rcases mem_insert.mp a with rfl|n
    · rfl
    rw [mem_singleton.mp n,p.assigned _ v]
  | openAt m b k =>
    rw [(w.hub_left m b).mpr ⟨_,m,rfl⟩]
    rcases spread_mem.mp a with ⟨j,c,rfl⟩|c
    · rw [w.outward]; exact k _ c
    exact k _ c

theorem Award.only (d : Award x t z i A) (w : Arrival x t)
    (p : z.Ordered (display x t)) (s : Covers x z) (v : z.on i) (a : j ∈ A) (r : z.on j) :
    j = i := by
  have u := d.owned w p v a
  cases d with
  | stay =>
    rcases mem_insert.mp a with h|h
    · exact h
    exact (p.passive _ v ((mem_singleton.mp h) ▸ r)).elim
  | openAt m b =>
    apply w.secondary p s m b _ r
    exact u.trans ((w.hub_left m b).mpr ⟨_,m,rfl⟩)

theorem Award.pass (d : Award x t z i (T i)) (w : Arrival x t)
    (p : z.Ordered (display x t)) (s : z.Opens (display x t) (display (release x) t) (drift x))
    (v : z.on i) :
    (z.roster (display x t) (drift x) T).pass (display (release x) t) i (z.via i) := by
  generalize k : T i = A at d
  cases d with
  | stay n =>
    have y := w.sealed_eq (j := z.target i) (by rw [p.assigned _ v]; exact n)
    exact p.offer s v (w.sealed_eq n).1 y.1 y.2 (by rw [k]; simp) (by rw [k]; simp)
  | openAt _ _ _ b =>
    refine ⟨_,?_,b⟩
    intro i a
    change pointer _ i ∈ T _
    rw [k]
    exact mem_image_of_mem _ a

theorem Arrival.offered (w : Arrival x t) (p : z.Ordered (display x t)) (l : Covers x z)
    (s : z.Opens (display x t) (display (release x) t) (drift x))
    (v : ∀ i, z.on i → Award x t z i (T i)) :
    z.Offered (display x t) (display (release x) t) (drift x) T :=
  ⟨fun i a _ => (v i a).owned w p a,fun i a _ => (v i a).only w p l a,
    fun i a => (v i a).pass w p s a⟩

end
end FastLDMI.Gliding
