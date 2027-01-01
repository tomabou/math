import FastLDMI.Window.Reopen

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Star Scan Polar Bundle Arbor Motion
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K]
  [Fintype U] [DecidableEq U] {h i j k : V} {B : Matrix V V K}
  {L M : Polar.Change V K} {P : Tier.Book V K} {Y : Tier.Bin V K} {θ : ℤ} {x y : Store V K} {d : Decision V K}
  {u : ℤ} {f g : V → K} {t : Finset V} {z : Trace (H V)}

theorem stays (w : Tier.Move P Y x L d u θ) (p : rename x d h = h)
    (r : d.mode h ≠ .pin) : packet (replace P.mate x d u h) = none := by
  classical
  cases a : d.mode h with
  | pin => contradiction
  | off =>
    obtain ⟨m,_⟩ := w.old_region p (Or.inr (by rw [a]; decide))
    rw [replace,a]; exact (w.still m a).1.no_packet
  | full =>
    obtain ⟨b,v⟩ := w.root_region p a
    rw [replace,a]
    by_cases k : Many x d h
    · simpa only [if_pos k] using (w.grow a b k).1.no_packet
    obtain ⟨m,l⟩ := w.old_region p (Or.inl k)
    simpa only [if_neg k] using (w.lengthen a b m (l.trans v) k).1.no_packet

theorem expires (w : Tier.Move P Y x L d u θ) (p : rename x d h = h)
    (r : below (stage P.mate x d u) h = some (y,f)) :
    d.mode h = .pin ∧ x.m h = h ∧
      ∃ M, Tier.Branch P (fun i => rename x d i = h) h x.q L u f y.toBed M := by
  classical
  change packet (replace P.mate x d u (rename x d h)) = _ at r
  rw [p] at r
  have a : d.mode h = .pin := by
    by_contra n
    rw [stays w p n] at r; contradiction
  obtain ⟨m,l⟩ := w.old_region p (Or.inr (by rw [a]; decide))
  refine ⟨a,m,?_⟩
  rw [replace,a] at r
  obtain ⟨t,r₀⟩ := w.node m
  rw [l] at t r₀
  cases e : x.nodes h with
  | point => rw [e] at r; contradiction
  | pair R J => rw [e] at r; contradiction
  | fork k v b g =>
    rw [e] at r t r₀
    simp only [shorter,packet,add_neg_eq_zero] at r
    split at r
    · rename_i h
      subst k
      obtain ⟨rfl,rfl⟩ := r
      cases t with
      | fork p _ => exact ⟨_,p⟩
      | held p _ => exact ((r₀.pinned p.owner).not_ge w.step).elim
    contradiction

end
end FastLDMI.Gliding
