import Rank2.Internal.BagRep

/-! The representative graph is prime. Conversely a prescribed prime
induced subgraph rules out a cover by three split sides. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Bag
open Set Naji
variable {V I : Type} {E : V → V → Prop} {f : V → V} {σ : I → V}
    {x y r u w : V} {i j k : I}

theorem tetra {a b c d : V}
    (full : ∀ i, i = a ∨ i = b ∨ i = c ∨ i = d)
    (h : E a c ∧ E b d ↔ E a d ∧ E b c) : Side E {a,b} := by
  apply Rectangle.of_pair
  intro i hi j hj
  simp at hi hj
  have ia : i = c ∨ i = d := by have := full i; tauto
  have jb : j = c ∨ j = d := by have := full j; tauto
  rcases ia with he|he <;> subst i <;> rcases jb with he|he <;> subst j <;> tauto

theorem no_four (q : ∀ i j, E i j ↔ E j i)
    (h : ∀ S, Side E S → S.Subsingleton ∨ Sᶜ.Subsingleton) (a b c d : V)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (full : ∀ i, i = a ∨ i = b ∨ i = c ∨ i = d) : False := by
  have aux (b c d : V) (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
      (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
      (r : ∀ i, i = a ∨ i = b ∨ i = c ∨ i = d) :
      ¬(E a c ∧ E b d ↔ E a d ∧ E b c) := by
    intro e
    rcases h _ (tetra r e) with h|h
    · exact ab (h (by simp) (by simp))
    exact cd (h (by simp [ac.symm,bc.symm]) (by simp [ad.symm,bd.symm]))
  have s := aux b c d ab ac ad bc bd cd full
  have t := aux c b d ac ab ad bc.symm cd bd (fun i => by have := full i; tauto)
  have r := aux d b c ad ab ac bd.symm cd.symm bc (fun i => by have := full i; tauto)
  rw [q d c,q d b] at r
  rw [q c b] at t
  tauto

theorem Cluster.prime [Finite I] (s : Cluster E x y r f) (q : Rep E f σ) :
    Naji.Prime (induce E σ) := by
  let D := induce E σ
  have t (i j) : D i j ↔ D j i := s.roots.graph.swap _ _
  refine ⟨fun {i j} => (t i j).mp,fun i => s.roots.graph.irref _,?_,s.simple q⟩
  have ne (a b : V) (ha : f a = a) (hb : f b = b) (n : a ≠ b) : q.at a ≠ q.at b :=
    fun e => n (ha.symm.trans (((q.eq _ _).mp e).trans hb))
  have xy := ne x y s.xmem s.ymem s.roots.ne
  have xr := ne x r s.xmem s.rmem (s.roots.graph.ne s.roots.xedge)
  have yr := ne y r s.ymem s.rmem (s.roots.graph.ne s.roots.yedge)
  obtain ⟨z,zx,zy,zr⟩ := s.four q
  let A : Set I := {q.at x,q.at y,q.at r,z}
  have e : A.ncard = 4 := ncard_eq_four.mpr
    ⟨_,_,_,_,xy,xr,zx.symm,yr,zy.symm,zr.symm,rfl⟩
  have h : A ⊂ univ := by
    refine ⟨subset_univ _,fun h => ?_⟩
    apply no_four t (s.simple q) _ _ _ _ xy xr zx.symm yr zy.symm zr.symm
    intro i
    have := h (mem_univ i)
    simpa only [A,mem_insert_iff,mem_singleton_iff] using this
  have := ncard_lt_ncard h
  rw [ncard_univ] at this
  omega

theorem Side.restrict {A : Set V} (q : Side E A) (σ : I → V) :
    Side (induce E σ) (σ ⁻¹' A) :=
  fun _ hi _ hj e _ hx _ hy => q _ hi _ hj e _ hx _ hy

theorem small_at {A : Set V} (p : Naji.Prime (induce E σ)) (q : Side E A)
    (i j : I) (hi : σ i ∉ A) (hj : σ j ∉ A) (ne : i ≠ j) :
    (σ ⁻¹' A).Subsingleton :=
  (p.simple _ (q.restrict σ)).resolve_right fun h => ne (h hi hj)

theorem Rigid.of_prime (p : Naji.Prime (induce E σ)) (ij : i ≠ j) (ik : i ≠ k)
    (jk : j ≠ k) : Rigid E (σ i) (σ j) (σ k) := by
  intro A B C r
  have a := small_at p r.left j k (disjoint_left.mp r.lr.symm r.second)
    (disjoint_left.mp r.lm.symm r.last) jk
  have b := small_at p r.right i k (disjoint_left.mp r.lr r.first)
    (disjoint_left.mp r.rm.symm r.last) ik
  have c := small_at p r.middle i j (disjoint_left.mp r.lm r.first)
    (disjoint_left.mp r.rm r.second) ij
  have all : (univ : Set I) ⊆ {i,j,k} := by
    intro l _
    simp only [mem_insert_iff,mem_singleton_iff]
    rcases r.cover (σ l) with h|h|h
    · exact .inl (a h r.first)
    · exact .inr (.inl (b h r.second))
    · exact .inr (.inr (c h r.last))
  have := p.finite
  have hu := ncard_le_ncard all
  rw [ncard_univ,ncard_eq_three.mpr ⟨i,j,k,ij,ik,jk,rfl⟩] at hu
  exact (by have := p.large; omega)

end Rank2.Internal.Bag
