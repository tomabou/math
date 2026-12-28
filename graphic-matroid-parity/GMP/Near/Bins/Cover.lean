import GMP.Near.Bins.Refers

/-!
# Exact coverage of the current members by the candidate queue
-/

namespace GMP.Near.Bins

variable {x : Epoch} {z : Depot} {q : Queue} {v : Ref} {u i b t : ℕ}
    {d : Prefix.Directory} {E : Type}

theorem Sends.bound (h : Sends x u v) (hu : u < heads x) :
    v.1 < totalBins x.1 := by
  rcases h with ⟨k,lt,rfl⟩ | rfl | ⟨j,m,_,rfl⟩
  · have bound : join (direct x) u k < binCount x.1 := join_lt hu lt
    simp only [block,totalBins]
    omega
  · simp only [unused,totalBins]; omega
  have := m.1
  simp only [solo,singleton,totalBins]
  omega

theorem Sends.owner (h : Sends x u v) (ok : Correct x) (hu : u < heads x)
    (m : Refers x v.1 i) : Bins.owner (file x.1) i = u := by
  rcases h with ⟨k,lt,rfl⟩ | rfl | ⟨j,_,eq,rfl⟩
  · have bound : join (direct x) u k < binCount x.1 := join_lt hu lt
    obtain ⟨hi,same,_⟩ := (refers_block ok bound).mp m
    exact (join_injective (ok.1.ready.local_lt ok.1.good hi) lt same).1
  · exact (m.zero ok.1).elim
  have same := (refers_single x i j).mp m
  exact same.symm ▸ eq

theorem Queued.covers (h : Queued x q) (ok : Correct x) (hi : i < length x.1) :
    ∃ t, Within x (owner (file x.1) i) t ∧ Refers x (locate q t).1 i := by
  by_cases m : Marked x i
  · obtain ⟨j,whereAt,eq⟩ := h.solo i m
    refine ⟨j,whereAt,?_⟩
    rw [eq]
    exact (refers_single x i i).mpr rfl
  have hk := ok.1.ready.local_lt ok.1.good hi
  obtain ⟨j,whereAt,eq⟩ := h.block _ (ok.1.good.fit i hi) _ hk
  refine ⟨j,whereAt,?_⟩
  rw [eq]
  exact (refers_block ok (ok.1.ready.code_lt ok.1.good i hi)).mpr ⟨hi,rfl,m⟩

theorem Queued.legal (h : Queued x q) (ok : Correct x) (ht : t < slots x) :
    (locate q t).1 < totalBins x.1 := by
  obtain ⟨u,hu,m⟩ := ok.within (n := heads x) ht
  exact (h.sound u hu t m).bound hu

theorem Inner.meaning (h : Inner x.1 d) (S : Snapshot E) (hb : b < totalBins x.1) :
    (pool x S).Inside (Prefix.span d b) i ↔
      ∃ j, Refers x b j ∧ row (file x.1) j = i ∧ S.active i := by
  rw [h.cell _ hb]
  constructor
  · rintro ⟨j,lo,hi,eq,free,live⟩
    exact ⟨atom x.1 j,⟨j,⟨lo,hi⟩,rfl,free⟩,eq,live⟩
  rintro ⟨_,⟨j,m,rfl,free⟩,eq,live⟩
  exact ⟨j,m.1,m.2,eq,free,live⟩

end GMP.Near.Bins
