import NR15.Root.M1Order
import NR15.Root.Segments

/-! Directed edges between the physical marks of reached components. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Flag
open NR53 NR53.Skew NR53.Skew.Hubs Finset Matrix NR15.Run
namespace M1
open NR15.Root.Flag.Topology NR53.Front
variable {F H U : Type} [Field F] [DecidableEq F] [Fintype U] {n : ℕ}
  {D : Family F (Fin n) U} {R : Hubs D H} {E : R.Resolution} {g : Guide E}
  {k l : H} {i j : Fin n} {x : Data F} {u : Desk F}
  {a b : ℕ}

open DNS DNS.Spine
abbrev Address := Stack × Mem ℕ
def place (a : Address) (i : Fin n) := a.1.2 i.val
def whereIs (a : Address) (v : MapData F) (j : ℕ) := markAt v (a.2 j)
def monic (v : MapData F) (j : ℕ) :=
  if j = markAt v j then 1 else factorAt v j
def normalized (a : Address) (v : MapData F) :=
  Stack.spread a.1 (fun _ => 0) (fun j => monic v (a.2 j))
def heads (a : Address) (v : MapData F) := buckets a.1 (whereIs a v) a.1.1
def sheets (a : Address) (v : MapData F) (h : Mem Stack) (w : Mem F) (k : ℕ) : Label F :=
  let b := h k
  let j := a.2 (b.2 0)
  (b,wideAt v j,if wideAt v j then a.1.2 k else a.1.2 (v.1.2.1 j),w)
def darks (a : Address) (v : MapData F) :=
  Stack.takeIf (fun j => decide (rateAt v (a.2 j) = 0)) a.1 a.1.1
def render (a : Address) (v : MapData F) (h : Mem Stack) (w : Mem F) (l : Stack) :
    Inventory F :=
  (l.1,tab (Stack.zero,false,0,fun _ => 0) l.1 (fun j => sheets a v h w (l.2 j)))
def display (a : Address) (v : MapData F) :=
  (render a v (heads a v) (normalized a v) (order v),darks a v)
def Index (a : Address) (n : ℕ) :=
  Stack.Lists a.1 (names (place (n:=n) a)) ∧ ∀ i : Fin n, a.2 (place a i) = i.val

variable {addr : Address}

theorem at_pin (w : Index addr n) (z : Shows (x,u) g) (k : H) :
    Stack.Lists (heads addr (x,u) (key g k))
      ((Path.scope E k).image (place addr)) := by
  have h := buckets_lists (o:=whereIs addr (x,u)) w.1 le_rfl (key g k)
  rw [show RangeCheck.support (addr.1.front addr.1.1) = _ from w.1.1] at h
  unfold heads
  convert h using 1
  ext j
  constructor
  · intro m
    obtain ⟨i,v,rfl⟩ := mem_image.mp m
    exact mem_filter.mpr ⟨named _ _,by
      rw [whereIs,w.2,z.pin,(Path.marker.mpr (Path.mem_scope.mp v))]; rfl⟩
  intro m
  obtain ⟨t,v⟩ := mem_filter.mp m
  obtain ⟨i,_,rfl⟩ := mem_image.mp t
  rw [whereIs,w.2,z.pin] at v
  exact mem_image_of_mem _ (Path.mem_scope.mpr (Path.marker.mp (Fin.ext v)))

theorem normalized_here (w : Index addr n) (z : Shows (x,u) g)
    (v : E.full k) (m : i ∈ Path.scope E k) :
    normalized addr (x,u) (place addr i) =
      ((E.row k (g.pin k))⁻¹ • E.row k) i := by
  have q := Path.mem_scope.mp m
  have n := (E.same q).mp v
  have t := (Path.marker (g:=g)).mpr q
  rw [normalized,Stack.spread_on (show place addr i ∈ _ from w.1.1.symm ▸ named _ _),
    monic,w.2,z.pin,z.value,Guide.coeff,t,← E.agree q,Pi.smul_apply,smul_eq_mul]
  by_cases y : i = g.pin k
  · rw [y,ite_eq_left rfl,inv_mul_cancel₀ (g.atPin v)]
  rw [ite_eq_right (mt Fin.ext y),ite_eq_left ⟨n,y⟩,div_eq_mul_inv,mul_comm]

end M1
end NR15.Root.Flag
