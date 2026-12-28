import GMP.Cluster.Rake.Base

/-!
# The initial boundary certificates of singleton clusters
-/

namespace GMP.Cluster.Rake

variable {N x y z : ℕ} {f : Shape}

theorem Base.low (_h : Base N f) (hx : Valid N x) :
    (leafLabel f x).low = 0 ↔ (start N f x).left = 0 := by
  rw [start_at f hx]
  by_cases eq : (startSlot f x).left = 0 <;> simp [leafLabel,eq]

theorem Base.upper (h : Base N f) (hx : Valid N x) :
    (leafLabel f x).top = 0 ↔ x = 1 := by
  have pos := (h.rise hx).1.1
  simp [leafLabel,Nat.ne_of_gt pos]

theorem Base.tip (h : Base N f) (hx : Valid N x) (nonzero : (leafLabel f x).low ≠ 0) :
    (leafLabel f x).low = x+1 := by
  have ne := mt (h.low hx).mpr nonzero
  rw [start_at f hx] at ne
  simp [leafLabel,ne]

theorem Base.branch (h : Base N f) (edge : Child (start N f) x y) :
    (leafLabel f x).low = (leafLabel f y).top := by
  have vx := start_live.mp edge.1
  obtain ⟨lt,ly⟩ := h.arbor.below x y edge
  have ne := mt (h.low vx).mp (show (start N f x).left ≠ 0 from
    fun zero => h.arbor.no_child zero edge)
  have gt := vx.1.trans_lt lt
  rw [h.tip vx ne]
  simp [leafLabel,gt.ne',(h.child vx (start_live.mp ly)).mp edge]

theorem Base.frontier_top (h : Base N f) (hx : Valid N x) (nx : x ≠ 1) :
    frontier N f {x} (f (x+1)).parent := by
  obtain ⟨⟨lo,hi⟩,lt,_⟩ := h.rise hx
  have ne := (h.dummy hx).not.mpr nx
  refine ⟨⟨x,hx,.inr rfl,rfl⟩,⟨(f (x+1)).parent-1,⟨by omega,by omega⟩,.inl (by omega),?_⟩⟩
  exact show (f (x+1)).parent-1 ≠ x from by omega

theorem Base.frontier_low (h : Base N f) (hx : Valid N x)
    (ne : (startSlot f x).left ≠ 0) : frontier N f {x} (x+1) := by
  have live := (start_live (f := f)).mpr hx
  have pos : 0 < (start N f x).left := by rw [start_at f hx]; exact Nat.pos_of_ne_zero ne
  let y := (start N f x).left
  have ch : Child (start N f) x y := ⟨live,pos,.inl rfl⟩
  obtain ⟨lt,ly⟩ := h.arbor.below x y ch
  have vy := start_live.mp ly
  exact ⟨⟨x,hx,.inl rfl,rfl⟩,⟨y,vy,.inr ((h.child hx vy).mp ch).symm,lt.ne'⟩⟩

theorem Base.leafExact (h : Base N f) (hx : Valid N x) : Band.Exact N f (leafLabel f x) := by
  constructor
  · intro a b
    have ne := mt (h.upper hx).mpr a
    rw [h.tip hx b]
    simpa [leafLabel,ne] using (h.rise hx).2.1
  intro z nz
  constructor
  · rintro (top|low)
    · have ne : (leafLabel f x).top ≠ 0 := top ▸ nz
      have diff := mt (h.upper hx).mpr ne
      have eq : z = (f (x+1)).parent := by simpa [leafLabel,diff] using top
      rw [eq]
      exact ⟨(h.rise hx).1,h.frontier_top hx diff⟩
    have ne : (leafLabel f x).low ≠ 0 := low ▸ nz
    have diff := mt (h.low hx).mpr ne
    rw [start_at f hx] at diff
    rw [low,h.tip hx ne]
    exact ⟨dest hx,h.frontier_low hx diff⟩
  rintro ⟨_,⟨e,_,hit,own⟩,⟨d,hd,other,out⟩⟩
  obtain rfl : e = x := own
  have diff : d ≠ e := out
  rcases hit with lower|upper
  · right
    have par : (f (d+1)).parent = e+1 := by unfold contact at other; omega
    have arc := (h.child hx hd).mpr par
    exact lower.trans (h.tip hx (fun eq => h.arbor.no_child ((h.low hx).mp eq) arc)).symm
  left
  have ne : e ≠ 1 := by
    intro eq
    have same := (h.dummy hx).mpr eq
    have different := (h.dummy hd).not.mpr (show d ≠ 1 by omega)
    unfold contact at other
    have := hd.1
    omega
  simpa [leafLabel,ne] using upper

theorem Base.frame (h : Base N f) : Frame N f (start N f) (leafLabel f) := by
  refine ⟨fun _ live => h.leafExact (start_live.mp live),
    fun _ live => h.upper (start_live.mp live),
    fun _ live => h.low (start_live.mp live),fun _ _ e => h.branch e,?_,?_⟩
  · intro x _ y _ ne
    simpa [leafLabel] using ne
  intro x live low e he touch
  have hx := start_live.mp live
  rw [h.tip hx low] at touch
  rcases touch with own|edge
  · exact .inl (show e = x from by omega)
  exact .inr ⟨e,(h.child hx he).mpr edge.symm,rfl⟩

end GMP.Cluster.Rake
