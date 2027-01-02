import NR53.TrailStep
import NR53.TrailBoard

/-! Increasing a compressed edge leaves its row cut unchanged and adds exactly one distance increment where the endpoints are separated. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys
section
open Matrix Finset Module Skew Classical
variable {F I V E U : Type} [Field F] [Fintype I] [Fintype V] [Fintype E]
  {r p h : ℕ} {A : Mat F r p} {J K : Selection p} {w : Fin p → ℤ}
namespace Cuts
variable (C : Cuts E V) (e : E) (d : ℕ)

def longer (C : Cuts E V) (e : E) (d : ℕ) : Cuts E V :=
  ⟨C.part,fun f => C.len f + if f = e then d else 0⟩

theorem lengthen (b : E → Prop) [DecidablePred b] :
    (∑ f, if b f then ((C.longer e d).len f : ℤ) else 0) =
      (∑ f, if b f then (C.len f:ℤ) else 0) + if b e then (d:ℤ) else 0 := by
  have a (f) : (if b f then ((C.longer e d).len f : ℤ) else 0) =
      (if b f then (C.len f:ℤ) else 0) + if f = e then (if b f then (d:ℤ) else 0) else 0 := by
    by_cases h : b f <;> simp [longer,h,apply_ite Nat.cast]
  simp_rw [a,sum_add_distrib]
  simp

theorem more_depth (x : V) :
    (C.longer e d).depth x = C.depth x + if x ∈ C.part e then (d:ℤ) else 0 :=
  C.lengthen e d (fun f => x ∈ C.part f)

theorem more_dist (x y : V) : (C.longer e d).dist x y =
    C.dist x y + if (x ∈ C.part e ↔ y ∈ C.part e) then 0 else (d:ℤ) := by
  simpa only [ite_not] using! (C.lengthen e d (fun f => ¬ (x ∈ C.part f ↔ y ∈ C.part f)))

end Cuts
end

/-! A pivot shear is invertible on every allowed restriction. A pivot omitted by the restriction has no coefficient on a retained site. -/
section
open Finset Matrix Skew Classical
variable {F I V E : Type} [Field F] [Fintype I] [Fintype V] [Fintype E]
  [DecidableEq I] [DecidableEq V] {A B C : Matrix I I F} {c : I → F}
  {j : I} {p s : I → ℤ} {a : I → I} {G : Set I} {d : ℕ}
variable {L : Set V} {D : Trail V} {i k : I}
  {w : I → ℤ} {root : I → I} {u t : ℤ} {m : V → F}
variable {b : I → I} {M : Matrix I I F → Matrix I I F}
variable {T : Board F I E V}
namespace Board

section
variable {S : Set I}

theorem undo_shear (v : Alt B) (z : c j = 0) :
    singleShear j (-c) (singleShear j c B) = B := by
  ext i k
  simp only [singleShear,of_apply,Pi.neg_apply,v.diagonal j,z]
  ring

theorem shear_action (j : I) (c : I → F) (B : Matrix I I F) (x : I → F) (i : I) :
    (singleShear j c B *ᵥ x) i =
      (B *ᵥ x) i + B i j * (c ⬝ᵥ x) + c i * (B *ᵥ x) j := by
  simp only [singleShear,mulVec,dotProduct,of_apply,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  ring

theorem shear_imp (v : Alt B) (z : c j = 0)
    (p : ∀ i ∈ S, c i ≠ 0 → j ∈ S) (w : NonsingularOn B S) :
    NonsingularOn (singleShear j c B) S := by
  intro x r u
  let t := c ⬝ᵥ x
  let y := x + t • axis F j
  have a : y = 0 := by
    apply w
    · intro i h
      by_cases b : i = j
      · subst i
        have l : t = 0 := by
          apply sum_eq_zero
          intro k _
          by_cases g : k ∈ S
          · rw [show c k = 0 from Classical.byContradiction (fun e => h (p k g e)),zero_mul]
          · rw [r _ g,mul_zero]
        simp [y,l,r _ h]
      simp [y,r _ h,axis,b]
    intro i h
    have l : c i * (B *ᵥ x) j = 0 := by
      by_cases e : c i = 0
      · rw [e,zero_mul]
      have q := u j (p i h e)
      rw [shear_action,v.diagonal,z] at q
      simp only [zero_mul,add_zero] at q
      rw [q,mul_zero]
    have q := u i h
    rw [shear_action,l,add_zero] at q
    rw [show y = x + t • axis F j from rfl,mulVec_add,mulVec_smul]
    have f : (B *ᵥ axis F j) i = B i j := by simp [axis,mulVec,dotProduct,Pi.single_apply]
    rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul,f,mul_comm]
    exact q
  have l : t = 0 := by
    apply sum_eq_zero
    intro i _
    by_cases e : i = j
    · rw [e,z,zero_mul]
    have t := congrFun a i
    simp [y,axis,e] at t
    rw [t,mul_zero]
  simpa [y,l] using a

theorem shear_iff (v : Alt B) (z : c j = 0)
    (p : ∀ i ∈ S, c i ≠ 0 → j ∈ S) :
    NonsingularOn (singleShear j c B) S ↔ NonsingularOn B S := by
  refine ⟨fun h => ?_,shear_imp v z p⟩
  have q := shear_imp (c:= -c) (j:=j) (single_alt v j c) (by simp [z])
    (fun i b e => p i b (neg_ne_zero.mp e)) h
  rwa [undo_shear v z] at q

end

/-! Coordinate change on physical axes, including all past contacts. The change cancels the shear on every possible continuation. -/
theorem plug_shear (f : I ↪ V) (j : I) (c : I → F) (B : Matrix I I F) :
    plug f (singleShear j c B) = singleShear (f j) (embed f c) (plug f B) := by
  ext x y
  by_cases u : ∃ i, x = f i
  · obtain ⟨i,rfl⟩ := u
    by_cases v : ∃ k, y = f k
    · obtain ⟨k,rfl⟩ := v
      simp only [plug_at,singleShear,of_apply,embed_at f.injective]
    · have g := not_exists.mp v
      simp only [singleShear,of_apply,plug_right g,embed_out g,zero_mul,mul_zero,add_zero]
  have g := not_exists.mp u
  simp only [singleShear,of_apply,plug_left g,embed_out g,zero_mul,mul_zero,add_zero]

theorem shear_sum (j : I) (c : I → F) (B A : Matrix I I F) :
    singleShear j c (A + B) = singleShear j c A + singleShear j c B := by
  ext i k
  simp only [singleShear,of_apply,Matrix.add_apply]
  ring

def shifted (T : Board F I E V) (j : I) (c : I → F) :=
  singleShear (T.port j) (-embed T.port c) T.mat

theorem shifted_models (h : T.Sound D s w root a p M) (v : Alt B)
    (z : c j = 0) (S : Set I) (u : Saturated root S)
    (stable : ∀ x ∈ T.names.keep S, embed T.port c x ≠ 0 → T.port j ∈ T.names.keep S) :
    NonsingularOn (T.shifted j c + plug T.port B) (T.names.keep S) ↔
      NonsingularOn (M (singleShear j c B)) S := by
  have f := v.plug T.port
  have r := single_alt f (T.port j) (embed T.port c)
  have l : embed T.port c (T.port j) = 0 := (embed_at T.port.injective c j).trans z
  have g := shear_iff (j:=T.port j) (c:= -embed T.port c) (S:=T.names.keep S)
    (h.fits.alt.add r) (by simp [l]) (fun x m t => stable _ m (neg_ne_zero.mp t))
  rw [shear_sum,undo_shear f l,← plug_shear] at g
  exact g.trans (h.models _ (single_alt v j c) S u)

/-! The inverse shear cannot introduce a cross-component contact or violate a price inequality. Both terms are included, even in characteristic two. -/
section

def Safe (T : Board F I E V) (D : Trail V) (a : I → I) (x y : V) :=
  a (T.anchor x) = a (T.anchor y) ∧ T.side x + T.side y = 0 ∧ D.dist x y ≤ T.fee x + T.fee y

theorem Safe.back {x y : V} (r : T.Safe D a x y) : T.Safe D a y x :=
  ⟨r.1.symm,(add_comm _ _).trans r.2.1,by rw [D.swap,add_comm];exact r.2.2⟩

variable (h : T.Sound D s w root a p M) (q : Shears s p a j c) (t₀ : D.depth (T.port j) = 0)
include h q t₀

theorem transfer {x y : V} (v : embed T.port c x ≠ 0) (b : T.mat (T.port j) y ≠ 0) :
    T.Safe D a x y := by
  have u : ∃ i, x = T.port i := by
    by_contra e
    exact v (embed_out (not_exists.mp e) _)
  obtain ⟨i,rfl⟩ := u
  rw [embed_at T.port.injective] at v
  obtain ⟨r,g,l⟩ := q.near i v
  have e := h.inside _ _ b
  obtain ⟨d,k⟩ := h.fits.legal _ _ b
  rw [h.price,t₀,D.center t₀] at k
  have := D.via (T.port i) y
  refine ⟨by rw [h.center,r,← e,h.center],?_,by rw [h.price];omega⟩
  rw [h.sign,g,← h.sign j]
  exact d

theorem shifted_safe (x y : V) (r : T.shifted j c x y ≠ 0) :
    T.Safe D a x y := by
  by_cases m : T.mat x y = 0
  · simp only [shifted,singleShear,of_apply,m,Pi.neg_apply,zero_add] at r
    by_cases l : (-embed T.port c y) * T.mat x (T.port j) = 0
    · rw [l,zero_add] at r
      obtain ⟨a,b⟩ := mul_ne_zero_iff.mp r
      exact transfer h q t₀ (neg_ne_zero.mp a) b
    obtain ⟨v,b⟩ := mul_ne_zero_iff.mp l
    exact (transfer h q t₀ (neg_ne_zero.mp v) (by rw [h.fits.alt.entry];exact neg_ne_zero.mpr b)).back
  exact ⟨h.inside _ _ m,h.fits.legal _ _ m⟩

end

/-! When a pivot is reused, the physical sign, the address set and all real fees stay fixed. The pivot fee alone pays for the edge extension. -/
section
variable {e : E} {x y : V}

section

def span (T : Board F I E V) (a : I → I) (j : I) :=
  {x | a (T.anchor x) = a j ∧ x ≠ T.port j}

def extendFee (T : Board F I E V) (j : I) (d : ℕ) (x : V) :=
  T.fee x + if x = T.port j then (d:ℤ) else 0

def reuse (T : Board F I E V) (j : I) (c : I → F) (e : E) (d : ℕ) :
    Board F I E V :=
  {T with mat := T.shifted j c, fee := T.extendFee j d, cuts := T.cuts.longer e d}

structure Reusable (T : Board F I E V) (D : Trail V) (a : I → I) (j : I) (e : E) : Prop where
  top : T.port j = T.names.extra e false
  central : D.depth (T.port j) = 0
  sites : ∀ x, T.toFieldBook.fixedSite x → (x ∈ T.cuts.part e ↔ x ∈ T.span a j)

variable (v : T.Reusable D a j e)
include v

theorem Reusable.ordinary (i : I) (d : ℕ) :
    T.extendFee j d (T.names.first i) = T.fee (T.names.first i) := by
  simp [extendFee,v.top,Names.extra,Names.first]

theorem Reusable.raised (h : T.Sound D s w root a p M) (d : ℕ) (f : E) :
    T.extendFee j d (T.names.extra f false) + T.extendFee j d (T.names.extra f true) =
      (T.cuts.longer e d).len f := by
  have z := h.fits.raised f
  by_cases b : f = e
  · subst f
    simp [extendFee,v.top,Names.extra,Cuts.longer] at z ⊢
    omega
  simp [extendFee,v.top,Names.extra,Cuts.longer,b] at z ⊢
  exact z

theorem Reusable.again (c : I → F) (d : ℕ) :
    (T.reuse j c e d).Reusable (D.move (T.span a j) d) a j e :=
  ⟨v.top,by
    change (D.move (T.span a j) d).depth (T.port j) = 0
    rw [Trail.depth_move,v.central]; simp [span],v.sites⟩

end

/-! The price of the extended pivot pays exactly the extra distance. For compressed cuts only the base and mandatory positions matter. -/
section

theorem adjust_safe (f : T.Safe D a x y) (d : ℕ) :
    T.side x + T.side y = 0 ∧
      (D.move (T.span a j) d).dist x y ≤ T.extendFee j d x + T.extendFee j d y := by
  obtain ⟨r,s,v⟩ := f
  refine ⟨s,?_⟩
  rw [Trail.dist_move]
  simp only [span,Set.mem_ofPred_eq,extendFee,r]
  by_cases d₁ : x = T.port j <;> by_cases d₂ : y = T.port j
  · simp only [ite_eq_left d₁,ite_eq_left d₂];split <;> omega
  · simp only [ite_eq_left d₁,ite_eq_right d₂];split <;> omega
  · simp only [ite_eq_right d₁,ite_eq_left d₂];split <;> omega
  · rw [ite_eq_left (and_congr Iff.rfl (iff_of_true d₁ d₂))]
    simp only [ite_eq_right d₁,ite_eq_right d₂,add_zero]; exact v

variable (h : T.Sound D s w root a p M) (v : T.Reusable D a j e)
include h v

theorem span_pair (l : root i = root k) :
    T.names.first i ∈ T.span a j ↔ T.names.first k ∈ T.span a j := by
  simp only [span,Set.mem_ofPred_eq,v.top,h.original,h.cover _ _ l]
  simp [Names.extra,Names.first]

theorem reuse_project (q : Shears s p a j c) (d : ℕ) :
    (T.reuse j c e d).toFieldBook.Projected (D.move (T.span a j) d) s root := by
  have b := h.fits
  refine ⟨b.realSide,b.together,?_,b.signs,b.across,v.raised h d,b.split,b.nested,
    single_alt b.alt _ _,?_,?_,?_⟩
  · intro i k l
    change (D.move (T.span a j) d).dist (T.names.first i) (T.names.first k) = 0
    rw [Trail.dist_move,b.paired _ _ l,ite_eq_left (span_pair h v l),add_zero]
  · intro x y r
    exact adjust_safe (shifted_safe h q v.central x y r) d
  · intro x l
    change (T.cuts.longer e d).depth x = _
    rw [Cuts.more_depth,Trail.depth_move,b.depth _ l,v.sites _ l]
  intro x y g l
  change (T.cuts.longer e d).dist x y = _
  rw [Cuts.more_dist,Trail.dist_move,b.dist _ _ g l,v.sites _ g,v.sites _ l]

end

/-! Reusing an existing pivot consumes no extra row or mandatory column, including the case of nonzero coefficients on old internal directions. -/
section
variable (h : T.Sound D s w root a p M) (v : T.Reusable D a j e)

include h

theorem extend_price (i : I) (j : I) (d : ℕ) :
    T.extendFee j d (T.port i) =
      spread p a j d i + (D.move (T.span a j) d).depth (T.port i) := by
  rw [extendFee,Trail.depth_move,h.price]
  simp only [spread,span,Set.mem_ofPred_eq,h.center,ne_eq,T.port.injective.eq_iff]
  by_cases b : i = j
  · subst i;simp; ring
  simp only [b,↓reduceIte,not_false_eq_true,and_true]
  split <;> omega

theorem extend_parity (x : V) (j : I) (d : ℕ) :
    (T.extendFee j d x - (D.move (T.span a j) d).depth x) % 2 =
      spread p a j d (T.anchor x) % 2 := by
  have := h.parity x
  rw [extendFee,Trail.depth_move]
  by_cases b : x = T.port j
  · subst x
    simp [span,spread,h.center] at this ⊢
    omega
  simp only [span,Set.mem_ofPred_eq,b,ite_false,ne_eq,not_false_eq_true,and_true,spread]
  split_ifs <;> omega

include v
theorem Sound.reuse (q : Shears s p a j c) (u : c j = 0) (d : ℕ) :
    (T.reuse j c e d).Sound (D.move (T.span a j) d) s w root a (spread p a j d)
      (fun B => M (singleShear j c B)) := by
  refine ⟨reuse_project h v q d,?_,h.original,h.center,h.pair,h.cover,h.held,
    fun x y r => (shifted_safe h q v.central x y r).1,h.sign,
    fun i => extend_price h i j d,fun x => extend_parity h x j d,?_⟩
  · intro i k l r
    change T.extendFee j d (T.names.first i) + T.extendFee j d (T.names.first k) = _
    rw [v.ordinary,v.ordinary,h.pairFee _ _ l r]
  intro B b S r
  apply shifted_models h b u S r
  intro x _ _
  rw [v.top]
  exact T.names.keep_extra _ _ _

end

/-! A component that still contains just the two ends of one original pair has no need for an auxiliary pair. All its internal contacts are zero. -/
section

structure SimplePart (T : Board F I E V) (root a : I → I) (s : I → ℤ) (j : I) : Prop where
  pure : ∀ f, a (T.anchor (T.names.extra f false)) ≠ a j
  mates : ∀ i, a i = a j → root i = root j
  two : ∀ i k, a i = a j → a k = a j → i ≠ k → i = j ∨ k = j
  same : ∀ i, a i = a j → s i = s j
  signed : s j = 1 ∨ s j = -1

def resetFee (T : Board F I E V) (a : I → I) (j : I) (d : ℕ) (x : V) :=
  if a (T.anchor x) = a j then
    if T.anchor x = j then T.fee x + d else T.fee x - d
  else T.fee x

def reset (T : Board F I E V) (a : I → I) (j : I) (d : ℕ) :=
  {T with fee := T.resetFee a j d}

variable (h : T.Sound D s w root a p M) (v : T.SimplePart root a s j)
include h v

theorem SimplePart.first (u : a (T.anchor x) = a j) : x = T.names.first (T.anchor x) := by
  obtain ⟨i,rfl⟩ := T.names.surjective x
  rcases i with i|⟨e,b⟩
  · change T.names.first i = T.names.first (T.anchor (T.names.first i))
    rw [h.original]
  cases b
  · exact (v.pure _ u).elim
  change a (T.anchor (T.names.extra e true)) = a j at u
  rw [← h.pair] at u
  exact (v.pure _ u).elim

theorem SimplePart.port (u : a i = a j) : T.port i = T.names.first i := by
  have b := v.first h (x:=T.port i) (by rw [h.center];exact u)
  rwa [h.center] at b

theorem SimplePart.sign (u : a (T.anchor x) = a j) : T.side x = s j := by
  exact (congrArg T.side (v.first h u)).trans ((h.fits.realSide _).trans (v.same _ u))

theorem SimplePart.off (r : T.mat x y ≠ 0) : a (T.anchor x) ≠ a j := by
  intro u
  have k := (h.fits.legal _ _ r).1
  rw [v.sign h u,v.sign h ((h.inside _ _ r).symm.trans u)] at k
  have := v.signed
  omega

theorem SimplePart.same_mat (c : I → F) : T.shifted j c = T.mat := by
  have g (x : V) : T.mat (T.port j) x = 0 := by
    by_contra b
    exact v.off h b (by rw [h.center])
  ext x y
  simp [shifted,singleShear,g,h.fits.alt.entry x (T.port j)]

end

/-! A shift internal to an ordinary pair is paid entirely by changing its two prices in opposite directions. -/
section
variable (h : T.Sound D s w root a p M) (v : T.SimplePart root a s j)

include h v

theorem simple_project (d : ℕ) :
    (T.reset a j d).toFieldBook.Projected D s root := by
  have b := h.fits
  refine ⟨b.realSide,b.together,b.paired,b.signs,b.across,?_,b.split,b.nested,b.alt,?_,b.depth,b.dist⟩
  · intro f
    change T.resetFee a j d (T.names.extra f false) + T.resetFee a j d (T.names.extra f true) = _
    rw [resetFee,ite_eq_right (v.pure f),resetFee,ite_eq_right (by rw [← h.pair]; exact v.pure f)]
    exact b.raised _
  intro x y r
  change _ ∧ D.dist x y ≤ T.resetFee a j d x + T.resetFee a j d y
  rw [resetFee,ite_eq_right (v.off h r),resetFee,ite_eq_right (by rw [← h.inside _ _ r]; exact v.off h r)]
  exact b.legal _ _ r

theorem simple_pair (d : ℕ) (u : i ≠ k) (r : root i = root k) :
    T.resetFee a j d (T.names.first i) + T.resetFee a j d (T.names.first k) = w i + w k := by
  have t := h.pairFee _ _ u r
  simp only [resetFee,h.original,h.cover _ _ r]
  by_cases b : a k = a j
  · rcases v.two i k ((h.cover i k r).trans b) b u with c|c
    · simp only [ite_eq_left b,ite_eq_left c,ite_eq_right (u.symm.trans_eq c)]
      omega
    simp only [ite_eq_left b,ite_eq_left c,ite_eq_right (u.trans_eq c)]
    omega
  simp only [ite_eq_right b];exact t

theorem Sound.reset (q : Shears s p a j c) (u : c j = 0) (d : ℕ) :
    (T.reset a j d).Sound D s w root a (spread p a j d)
      (fun B => M (singleShear j c B)) := by
  refine ⟨simple_project h v d,fun _ _ => simple_pair h v d,h.original,h.center,h.pair,h.cover,
    h.held,h.inside,h.sign,?_,?_,?_⟩
  · intro x
    change T.resetFee a j d (T.port x) = spread p a j d x + D.depth (T.port x)
    rw [resetFee,h.center,h.price,spread]
    split_ifs <;> omega
  · intro x
    change (T.resetFee a j d x - D.depth x) % 2 = spread p a j d (T.anchor x) % 2
    have := h.parity x
    rw [resetFee,spread]
    split_ifs <;> omega
  intro B b S r
  have g : ∀ x ∈ T.names.keep S, embed T.port c x ≠ 0 → T.port j ∈ T.names.keep S := by
    intro x m w
    have z : ∃ i, x = T.port i := by
      by_contra e
      exact w (embed_out (not_exists.mp e) _)
    obtain ⟨i,rfl⟩ := z
    rw [embed_at T.port.injective] at w
    have m₀ := (q.near i w).1
    rw [v.port h m₀,T.names.keep_first] at m
    rw [v.port h (i:=j) rfl,T.names.keep_first]
    exact (r i j (v.mates i m₀)).mp m
  have y := shifted_models h b u S r g
  rw [v.same_mat h] at y
  exact y

end

end

end Board
end

end NR53.Phys
