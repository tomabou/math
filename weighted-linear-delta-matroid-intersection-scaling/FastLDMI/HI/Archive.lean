import FastLDMI.HI.Atlas

/-!
# Recording a fresh block

Every old interior is either disjoint from the new one or contained
in it, with strictly fewer real pairs in the latter case. In particular
the masks of different records never coincide.
-/
namespace FastLDMI.HI
open LDMI Finset Frozen Ledger

variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
    [Fintype T] [Fintype I] [Fintype R] [Field K]
    {B C : Board T I R K} {d : ℕ} {e a : V T I R}
    {H : Finset (V T I R)} {L : Ledger (V T I R)}
    {s t : LogItem (V T I R)}

namespace Event
variable (step : Event B d C H e a) (old : Canopy B d)
include step old

theorem new_real : (realSet (H.erase e)).Nonempty := by
  obtain ⟨i,hi⟩ := step.inhabitants old
  obtain ⟨r,_,_,eq,_⟩ := step.grown
  exact ⟨i,in_realSet.mpr (mem_erase.mpr ⟨by simp [eq,fst,bud],hi⟩)⟩

variable (atlas : Atlas B L)
include atlas

theorem inclusion (m : s ∈ L) : Disjoint s.zone (H.erase e) ∨
    (s.zone ⊆ H.erase e ∧ realSet s.zone ⊂ realSet (H.erase e)) := by
  obtain ⟨f,mem,sub⟩ := atlas.covered _ m
  have block : s.zone ⊆ B.block f := sub.trans (erase_subset ..)
  by_cases k : f ∈ H
  · obtain ⟨i,hi,no⟩ := step.grows old mem k
    have proper := sub.trans (step.interior_contains old mem k)
    exact .inr ⟨proper,real_mono proper,fun rev => no (block (in_realSet.mp
      (rev (in_realSet.mpr hi))))⟩
  exact .inl ((step.excludes mem k).mono block (erase_subset ..))

theorem bigger (m : s ∈ L) : ¬ H.erase e ⊆ s.zone := by
  intro sub
  rcases step.inclusion old atlas m with no|big
  · obtain ⟨i,hi⟩ := step.new_real old
    exact disjoint_left.mp no (sub (in_realSet.mp hi)) (in_realSet.mp hi)
  exact big.2.2 (real_mono sub)

theorem archive : Atlas C (add L H e) := by
  have fr := step.canopy old
  have p := step.claim
  have eq : C.zone e = H.erase e := by rw [Board.zone,p.room old.toForest]
  have cases (r : LogItem (V T I R)) (m : r ∈ add L H e) :
      r = ⟨e,H.erase e,true,0⟩ ∨ ∃ t ∈ L, r = close H t := by
    rcases List.mem_cons.mp m with z|z
    · exact .inl z
    obtain ⟨t,n,q⟩ := List.mem_map.mp z
    exact .inr ⟨t,n,q.symm⟩
  constructor
  · intro r m
    rcases cases r m with rfl|⟨t,n,rfl⟩
    · exact eq ▸ fr.proper p.enters
    exact (atlas.proper _ n).mono step.used
  · intro r m
    rcases cases r m with rfl|⟨t,n,rfl⟩
    · exact step.new_real old
    exact atlas.inhabited t n
  · intro r m alive
    rcases cases r m with rfl|⟨t,n,rfl⟩
    · exact ⟨p.enters,eq.symm⟩
    change (if t.name ∈ H then false else t.live) = true at alive
    split at alive
    · contradiction
    rename_i no
    obtain ⟨mem,sz⟩ := atlas.current _ n alive
    change t.name ∈ C.heads ∧ t.zone = C.zone t.name
    rw [p.heads,Board.zone,step.install.old_block mem no]
    exact ⟨mem_insert_of_mem (mem_sdiff.mpr ⟨mem,no⟩),sz⟩
  · intro f m
    rw [p.heads] at m
    rcases mem_insert.mp m with rfl|k
    · exact ⟨_,List.mem_cons_self,rfl,rfl⟩
    obtain ⟨mem,no⟩ := mem_sdiff.mp k
    obtain ⟨r,l,t,h⟩ := atlas.active _ mem
    exact ⟨close H r,List.mem_cons_of_mem _ (List.mem_map_of_mem l),
      by simp [close,h,no,t],h⟩
  · intro r m
    rcases cases r m with rfl|⟨t,n,rfl⟩
    · exact ⟨e,p.enters,eq.ge⟩
    obtain ⟨f,mem,sub⟩ := atlas.covered _ n
    by_cases k : f ∈ H
    · exact ⟨e,p.enters,by rw [eq]; exact sub.trans (step.interior_contains old mem k)⟩
    refine ⟨f,by rw [p.heads]; exact mem_insert_of_mem (mem_sdiff.mpr ⟨mem,k⟩),?_⟩
    rw [Board.zone,step.install.old_block mem k]; exact sub
  · change (H.erase e :: (L.map (close H)).map LogItem.zone).Nodup
    rw [List.nodup_cons,List.map_map]
    change H.erase e ∉ L.map LogItem.zone ∧ (L.map LogItem.zone).Nodup
    refine ⟨?_,atlas.distinct⟩
    intro bad
    obtain ⟨r,m,h⟩ := List.mem_map.mp bad
    exact step.bigger old atlas m h.ge
  · intro i hi j hj
    rcases cases i hi with rfl|⟨s,m,rfl⟩ <;> rcases cases j hj with rfl|⟨t,n,rfl⟩
    · exact .inl Subset.rfl
    · exact .inr ((step.inclusion old atlas n).elim (fun d => .inr d.symm) (fun b => .inl b.1))
    · exact (step.inclusion old atlas m).elim (fun d => .inr (.inr d)) (fun b => .inl b.1)
    exact atlas.laminar s m t n
  intro i hi j hj sub
  rcases cases i hi with rfl|⟨s,m,rfl⟩ <;> rcases cases j hj with rfl|⟨t,n,rfl⟩
  · exact (sub.2 Subset.rfl).elim
  · exact (step.bigger old atlas n sub.1).elim
  · rcases step.inclusion old atlas m with no|k
    · obtain ⟨x,p⟩ := atlas.nonempty m
      exact (disjoint_left.mp no p (sub.1 p)).elim
    exact k.2
  exact atlas.growth s m t n sub

end Event
end FastLDMI.HI
