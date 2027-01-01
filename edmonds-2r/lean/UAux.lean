import UAuxReduce

/-! # Uniform arithmetic in the working field F(t)

The controller sees only base-field addresses. Each gate first produces
a fraction of degrees at most 2b. The checked compression routine then
returns two coefficient blocks of length b+1, ready for the next gate.
-/

set_option autoImplicit false
namespace SymbolicRank.Uniform

variable {b : ℕ}

namespace FractionOps

def swap (x : Representation b) : Representation b := ⟨x.den,x.num⟩

def rawMul (x y : Representation b) : Job (Representation (2*b)) := do
  let p ← product x.num y.num
  let q ← product x.den y.den
  pure ⟨p,q⟩

def rawSum (plus : Bool) (x y : Representation b) : Job (Representation (2*b)) := do
  let u ← product x.num y.den
  let v ← product x.den y.num
  let p ← combine plus u v
  let q ← product x.den y.den
  pure ⟨p,q⟩

def rawGate (op : Gate) (x y : Representation b) : Job (Representation (2*b)) :=
  match op with
  | .add => rawSum true x y
  | .sub => rawSum false x y
  | .mul => rawMul x y
  | .div => rawMul x (swap y)

end FractionOps

open FractionOps

def Job.auxGate (op : Gate) (x y : Representation b) : Job (Representation b) := do
  let z ← rawGate op x y
  compress z

variable {F : Type} [Field F] {s : Tape F} {x y : Representation b} {u v : Aux F}

theorem Tape.Rep.inv (a : s.Rep x u) (nz : u ≠ 0) : s.Rep (FractionOps.swap x) u⁻¹ := by
  obtain ⟨P,Q,n,d,qn,eq⟩ := a
  refine ⟨Q,P,d,n,?_,?_⟩
  · exact fun h => nz (eq.trans ((AuxPoly.frac_zero_iff qn).mpr h))
  · rw [eq,inv_div]

variable [Height F] [DecidableEq F]

namespace FractionOps

theorem rawMul_checked (a : s.Rep x u) (a' : s.Rep y v) (flat : ∀ z : F, ht z = 0) :
    Checks s (rawMul x y) (4 * polyFee b) 0 (fun t z => t.Rep z (u * v)) := by
  obtain ⟨P,Q,hp,hq,qn,eq⟩ := a
  obtain ⟨R,S,hr,hs,sn,es⟩ := a'
  unfold rawMul
  refine (product_checked hp hr flat).bind' (d := polyFee b) (by omega) le_rfl ?_
  intro t st p n
  refine (product_checked (hq.use st) (hs.use st) flat).bind' (d := 0) le_rfl le_rfl ?_
  intro w tw q d
  exact .done ⟨P*R,Q*S,n.use tw,d,mul_ne_zero qn sn,
    by rw [eq,es,map_mul,map_mul,div_mul_div_comm]⟩

theorem rawSum_checked (plus : Bool) (a : s.Rep x u) (a' : s.Rep y v)
    (flat : ∀ z : F, ht z = 0) :
    Checks s (rawSum plus x y) (4 * polyFee b) 0
      (fun t z => t.Rep z (if plus then u+v else u-v)) := by
  obtain ⟨P,Q,hp,hq,qn,eq⟩ := a
  obtain ⟨R,S,hr,hs,sn,es⟩ := a'
  unfold rawSum
  refine (product_checked hp hs flat).bind' (d := 3 * polyFee b) (by omega) le_rfl ?_
  intro t st m left
  refine (product_checked (hq.use st) (hr.use st) flat).bind'
    (d := 2 * polyFee b) (by omega) le_rfl ?_
  intro w tw k right
  refine (combine_checked plus (left.use tw) right flat).bind'
    (d := polyFee b) (by omega) le_rfl ?_
  intro r wr p n
  have sr := st.trans (tw.trans wr)
  refine (product_checked (hq.use sr) (hs.use sr) flat).bind' (d := 0) le_rfl le_rfl ?_
  intro h rh q d
  refine Checks.done ⟨_,_,n.use rh,d,mul_ne_zero qn sn,?_⟩
  rw [eq,es]
  cases plus
  · simp only [AuxPoly.combine,Bool.false_eq_true,if_false,map_sub,map_mul]
    exact div_sub_div _ _ (aux_map_ne qn) (aux_map_ne sn)
  · simp only [AuxPoly.combine,if_true,map_add,map_mul]
    exact div_add_div _ _ (aux_map_ne qn) (aux_map_ne sn)

theorem rawGate_checked (op : Gate) (a : s.Rep x u) (a' : s.Rep y v)
    (safe : op = .div → v ≠ 0) (flat : ∀ z : F, ht z = 0) :
    Checks s (rawGate op x y) (4 * polyFee b) 0 (fun t z => t.Rep z (op.eval u v)) := by
  cases op with
  | add => exact rawSum_checked true a a' flat
  | sub => exact rawSum_checked false a a' flat
  | mul => exact rawMul_checked a a' flat
  | div =>
    exact (rawMul_checked a (a'.inv (safe rfl)) flat).map
      (fun _ _ _ m => m.congr (div_eq_mul_inv _ _).symm)

end FractionOps

/-- Cost and safety of one gate over F(t), run over F. -/
theorem Checks.auxGate (op : Gate) (a : s.Rep x u) (a' : s.Rep y v)
    (safe : op = .div → v ≠ 0) (small : ht (op.eval u v) ≤ b)
    (flat : ∀ z : F, ht z = 0) :
    Checks s (Job.auxGate op x y) (auxFee b) 0 (fun t z => t.Rep z (op.eval u v)) := by
  unfold Job.auxGate
  exact (rawGate_checked op a a' safe flat).bind' (gate_fee b) le_rfl
    (fun _ _ _ out => compress_checked out small flat)

end SymbolicRank.Uniform
