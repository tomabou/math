import FastLDMI.Maintain.Lengthen

/-! # Decreasing a branch and identifying the zero-length cases -/
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arbor.Change
open Polar Motion
noncomputable section
variable {V K : Type} [Field K] [DecidableEq V] [Fintype V]
  {P : Input V K} {h i j : V} {L : Matrix V V K}
  {x : Store V K} {u : ℤ} {d : Decision V K}

variable (z : Arbor.Change P x L d u)
include z

theorem shorten (m : x.m h = h) (p : d.mode h = .pin) :
    Tip P (fun i => x.m i = h) h (d.next x.m x.q u) (d.forward * L)
      (shorter u (x.nodes h)) := by
  let C := fun i => x.m i = h
  have a : Agrees C (d.next x.m x.q u) (d.next x.m x.q u) L (d.forward * L) := by
    refine ⟨fun _ _ => rfl,fun i j b _ => z.unchanged ?_ j⟩
    rw [← z.same (z.stable i),show x.m i = h from b,p]; decide
  have y := z.node m
  have t := z.shift_pin p
  cases e : x.nodes h with
  | point =>
    rw [e] at y; cases y with
    | point b => exact .closed ((Real.point b).congr rfl a)
  | pair R J =>
    rw [e] at y; cases y with
    | pair b =>
      have v := b.retouch z.alt Retouch.refl (by simp) t b.read
      exact .closed ((Real.pair v).congr rfl a)
  | fork l f w b =>
    rw [e] at y; cases y with
    | @fork _ _ _ _ _ _ _ M _ k kids =>
      have v := z.time.length h l f w b (by rw [m,e]) p
      rcases v.eq_or_lt with rfl|g
      · rw [shorter,add_neg_cancel]
        have s (i : V) (r : C i) : d.next x.m x.q u i = w.q i := by
          rw [t _ r,k.prices _ r]; split <;> omega
        refine Tip.expired (y := ⟨w,b⟩) (M := M) ⟨k.low,kids⟩ k.ready.1
          (fun i r n => ?_) s ?_
        · rw [s _ m,s _ r]; exact k.ready.2 _ r n
        intro U _ _ e v j a₀
        rw [a.matrix v]; exact k.map v _ a₀
      exact .closed ((Real.fork (k.length t (by omega)) kids).congr rfl a)

theorem stage_part (p : rename x d h = h) :
    Tip P (fun i => rename x d i = h) h (d.next x.m x.q u) (d.forward * L)
      (replace P.mate x d u h) := by
  classical
  cases s : d.mode h with
  | off =>
    obtain ⟨m,a⟩ := z.old_region p (Or.inr (by rw [s]; decide))
    rw [← a,replace,s]; exact .closed (z.still m s)
  | pin =>
    obtain ⟨m,a⟩ := z.old_region p (Or.inr (by rw [s]; decide))
    rw [← a,replace,s]; exact z.shorten m s
  | full =>
    obtain ⟨w,a⟩ := z.root_region p s
    rw [a,replace,s]
    apply Tip.closed
    by_cases r : Many x d h
    · simpa only [if_pos r] using z.grow s w r
    obtain ⟨m,b⟩ := z.old_region p (Or.inl r)
    simpa only [if_neg r] using z.lengthen s w m (b.trans a)

theorem pending : Pending P (stage P.mate x d u) (d.forward * L) :=
  ⟨z.fixed,fun _ => z.stage_part,z.local_new,z.unit,z.contact,z.time.price⟩

end
end FastLDMI.Arbor.Change
