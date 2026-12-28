import GMP.Time.Search.MiniMasks

/-!
# Eligible pairs and strict priority minima
-/

namespace GMP.Search.Mini

open GMP.Cost GMP.Queries.Digit

def rowFirst (k : ℕ) (R L : Rel) : Rel :=
  fun i j => R i j ∧ ∀ z < k, R i z → ¬ L z j

def colFirst (k : ℕ) (R H : Rel) : Rel :=
  fun i j => R i j ∧ ∀ z < k, R z j → ¬ H z i

def mutualR (k : ℕ) (R H L : Rel) : Rel := andR (rowFirst k R L) (colFirst k R H)

def earliest (k : ℕ) (R H L : Rel) : Rel :=
  fun i j => rowFirst k R L i j ∧ ∀ x < k, ∀ y < k, R x y → ¬ H x i

def cleanRow (z : Request) :=
  Cost.bind (times z) fun t => exclude (z.1,z.2.1,t)

def cleanCol (z : Request) :=
  Cost.bind (reverse (z.1,z.2.2)) fun h =>
  Cost.bind (times (z.1,h,z.2.1)) fun t =>
  exclude (z.1,z.2.1,t)

abbrev Priority := Kit × ℕ × ℕ × ℕ

def mutualMask (z : Priority) : Run ℕ :=
  Cost.bind (cleanRow (z.1,z.2.1,z.2.2.2)) fun a =>
  Cost.bind (cleanCol (z.1,z.2.1,z.2.2.1)) fun b =>
  both (z.1,a,b)

def firstMask (z : Priority) : Run ℕ :=
  let t := z.1
  let r := z.2.1
  Cost.bind (cleanRow (t,r,z.2.2.2)) fun a =>
  Cost.bind (reverse (t,z.2.2.1)) fun h =>
  Cost.bind (times (t,h,r)) fun e =>
  Cost.bind (mask (t,e)) fun m =>
  Cost.bind (times (t,m,r)) fun b =>
  exclude (t,a,b)

theorem cleanRow_expr : Expr Bit cleanRow := by certify_cost [times_expr,exclude_expr]
theorem cleanCol_expr : Expr Bit cleanCol := by certify_cost [reverse_expr,times_expr,exclude_expr]
theorem mutualMask_expr : Expr Bit mutualMask := by
  certify_cost [cleanRow_expr,cleanCol_expr,both_expr]
theorem firstMask_expr : Expr Bit firstMask := by
  certify_cost [cleanRow_expr,reverse_expr,times_expr,mask_expr,exclude_expr]

theorem cleanRow_cost (z : Request) : (cleanRow z).2 = 13 := rfl
theorem cleanCol_cost (z : Request) : (cleanCol z).2 = 20 := rfl
theorem mutualMask_cost (z : Priority) : (mutualMask z).2 = 41 := rfl
theorem firstMask_cost (z : Priority) : (firstMask z).2 = 69 := rfl

namespace Kit.Valid

variable {k a b c : ℕ} {R L H : Rel} {t : Kit} (v : Kit.Valid k t)
include v

theorem cleanRow (r : Represents k a R) (l : Represents k b L) :
    Represents k (Mini.cleanRow (t,a,b)).1 (rowFirst k R L) := by
  apply (v.exclude r (v.times r l)).congr
  intro i _ j _
  exact and_congr_right fun _ => ⟨fun h z hz q p => h ⟨z,hz,q,p⟩,
    fun h ⟨z,hz,q,p⟩ => h _ hz q p⟩

theorem cleanCol (r : Represents k a R) (h : Represents k b H) :
    Represents k (Mini.cleanCol (t,a,b)).1 (colFirst k R H) := by
  apply (v.exclude r (v.times (v.reverse h) r)).congr
  intro i _ j _
  exact and_congr_right fun _ => ⟨fun h z hz q p => h ⟨z,hz,p,q⟩,
    fun h ⟨z,hz,p,q⟩ => h _ hz q p⟩

theorem mutualMask (r : Represents k a R) (h : Represents k b H) (l : Represents k c L) :
    Represents k (Mini.mutualMask (t,a,b,c)).1 (mutualR k R H L) :=
  v.both (v.cleanRow r l) (v.cleanCol r h)

theorem firstMask (r : Represents k a R) (h : Represents k b H) (l : Represents k c L) :
    Represents k (Mini.firstMask (t,a,b,c)).1 (earliest k R H L) := by
  apply (v.exclude (v.cleanRow r l) (v.times (v.mask (v.times (v.reverse h) r)) r)).congr
  intro i hi j _
  apply and_congr_right
  intro ok
  constructor
  · intro old x hx y hy z past
    exact old ⟨i,hi,⟨rfl,y,hy,x,hx,past,z⟩,ok.1⟩
  rintro old ⟨_,_,⟨rfl,y,hy,x,hx,past,z⟩,_⟩
  exact old _ hx _ hy z past

end Kit.Valid

end GMP.Search.Mini

