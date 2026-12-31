import Rank2.Internal.SpinChoice
import Rank2.Internal.SpinRatio

/-! Paid chart selection, direction choice and compilation of a
single polynomial row. Only the constant eight-site fragments use
the static size bound. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Sack

variable {m n d h H : ℕ} {K : Type} [Field K] [DecidableEq K]
    {g : Gauge K} {z : Fin d → K} {a : Left m K} {C : Mid m K} {b : Right m K}
    {s : Fin 6 → Fin m} {τ : Fin n → Fin m} {r : Directory m}

omit [DecidableEq K] in
theorem Setup.raise (hi : Setup g h z a C b) (hh : h ≤ H) :
    Setup g H z a C b :=
  ⟨hi.low.mono hh,hi.bound.trans hh,hi.inj,hi.pairwise,hi.active⟩

omit [DecidableEq K] in
theorem Setup.focus (hi : Setup g h z a C b) (s : Fin 6 → Fin m) (r : Directory m) :
    Low g h (Focus d m) (focus z a C b s r) :=
  ⟨⟨hi.low,fun _ => trivial⟩,(low_list g r).mono (Nat.zero_le _)⟩

namespace Spin
open Cut Surface

variable {A : Wire} {p : Code A (Probe d m)} {x : A K}
    {q : Code A Move} {u v : K}

def eightP (s : Fin 6 → SiteAddr A m) (i j : SiteAddr A m) : Fin 8 → SiteAddr A m :=
  ![s 0,s 1,s 2,s 3,s 4,s 5,i,j]

def gather (p : Code A (Probe d m)) (i j : Fin m) :=
  Read.data (Docket.table (p.seq .fst)) (Docket.rows (p.seq .fst))
    (eightP (fun k => .atIdx (p.seq .snd) k) (.addr i) (.addr j))

def chart (p : Code A (Probe d m)) (i j : Fin m) : Code A (Face 8) :=
  .seq (gather p i j) (Dense.load 8)

def chartW := Read.dataW 8 42 + Dense.area 8 4

theorem chart_ok (hi : Setup g h z a C b) (hp : Peek g p x (probe z a C b s)) (i j : Fin m) :
    Cost g (chart p i j) x ((initial a C b).part (eight s i j)) chartW h := by
  have hd : Docket.Valid g h (p.seq .fst) x z a C b := ⟨hp.left,hi.low,hi.inj⟩
  have hs := hp.right.cost (h := 0) (fun _ => trivial)
  have ha : Addresses g (eightP (fun k => .atIdx (p.seq .snd) k) (.addr i) (.addr j))
      x (eight s i j) := by
    intro k
    fin_cases k
    · exact (hs.get 0).weaken (by decide) le_rfl
    · exact (hs.get 1).weaken (by decide) le_rfl
    · exact (hs.get 2).weaken (by decide) le_rfl
    · exact (hs.get 3).weaken (by decide) le_rfl
    · exact (hs.get 4).weaken (by decide) le_rfl
    · exact (hs.get 5).weaken (by decide) le_rfl
    · exact (Cost.addr g x i).weaken (by decide) le_rfl
    · exact (Cost.addr g x j).weaken (by decide) le_rfl
  have hc := hd.data_ok ha
  have hr := hc.seq (Dense.load_ok hc.low.1 hc.low.2.1 hc.low.2.2 hi.bound)
  rw [max_self] at hr
  rw [initial,part_shape]
  exact hr

def block (hd : 23 ≤ d) (p : Code A (Probe d m)) (o : Fin m) : Code A Compact :=
  .pair (.tab fun i => (Docket.letters (p.seq .fst)).atIdx (i.castLE hd)) (chart p o o)

opaque fixedSelect : {q : Code Compact Move // q = select} := ⟨select,rfl⟩
def probeSelect : Code Compact Move := fixedSelect.val

theorem probeSelect_eq : probeSelect = select := fixedSelect.property

def aim (hd : 23 ≤ d) (o : Fin m) : Code (Focus d m) Move :=
  .seq (block hd .fst o) probeSelect

def aimW := 92 + chartW + cap probeSelect
def aimH (h : ℕ) := max h (cap probeSelect * (h+1))

theorem aim_ok (hi : Setup g h z a C b) (he : Seed a C b s τ) (hd : 23 ≤ d) (o : Fin m)
    (r : Directory m) :
    Yields g (aim hd o) (focus z a C b s r)
      (fun p => Direction (initial a C b) s p.1 p.2) aimW (aimH h) := by
  have hp := Peek.fst (A := Probe d m) (B := ListW m) g (probe z a C b s) r
  have hv : Docket.Valid g h (.seq .fst .fst : Code (Focus d m) _) (focus z a C b s r) z a C b :=
    ⟨hp.left,hi.low,hi.inj⟩
  have hz := Cost.table (v := z ∘ Fin.castLE hd)
    (p := fun i : Fin 23 => (Docket.letters (.seq .fst .fst : Code (Focus d m) _)).atIdx (i.castLE hd))
    (fun i => hv.alphabet.get (i.castLE hd))
  have hb := hz.pair (chart_ok hi hp o o)
  rw [Fintype.card_fin,max_self] at hb
  refine ⟨_,hb.fixed probeSelect,?_⟩
  rw [probeSelect_eq]
  exact select_ok he.minor (hi.inj.comp (Fin.castLE_injective hd)) o o

/-- Keep the constant coefficient family folded in size expressions.
The equality used by the evaluator is stored with its definition. -/
opaque coefficients : {v : Goal → Code Payload (Point 49) //
    ∀ e, v e = (objective e).vector 49} :=
  ⟨fun e => (objective e).vector 49, fun _ => rfl⟩

def coeff (e : Goal) : Code Payload (Point 49) := coefficients.val e

theorem coeff_eq (e : Goal) : coeff e = (objective e).vector 49 :=
  coefficients.property e

def coeffW := ∑ e : Goal, cap (coeff e)

theorem coeff_le (e : Goal) : cap (coeff e) ≤ coeffW :=
  Finset.single_le_sum (f := fun e => cap (coeff e)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ e)

def emit (p : Code A (Probe d m)) (q : Code A Move) (i j : Fin m) (e : Goal) : Code A (Point 49) :=
  .seq (.pair q (chart p i j)) (coeff e)

def emitW := chartW + coeffW
def emitH (h : ℕ) := max h (coeffW * (h+1))

theorem emit_ok (hi : Setup g h z a C b) (hp : Peek g p x (probe z a C b s))
    (hq : Cost g q x (u,v) 0 h) (i j : Fin m) (e : Goal) :
    Cost g (emit p q i j e) x (val (coeff e) (carry (initial a C b) s u v i j))
      emitW (emitH h) := by
  have hh := hq.pair (chart_ok hi hp i j)
  rw [max_self,zero_add] at hh
  exact (hh.fixed (coeff e)).weaken (Nat.add_le_add_left (coeff_le e) _)
    (max_le_max le_rfl (Nat.mul_le_mul_right _ (coeff_le e)))

theorem coeff_ok (e : Goal) (y : Payload K) (t : K) :
    Fast.value (val (coeff e) y) t = (objective e).atValue y t := by
  rw [coeff_eq]
  exact (objective e).vector_ok (Nat.lt_succ_of_le (objective_deg e)) y t

end Spin
end Rank2.Internal.Sack
