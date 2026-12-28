import GMP.Tour.History.Width

/-!
# A crossing query on the current tour

Four scalar rank lookups suffice. The remaining operations are the
four strict comparisons and the binary field additions.
-/

namespace GMP.Tour

open GMP.Cost GMP.Reduction.ArrayCode GMP.Queries.Digit

def before (a b : ℕ) : Run Bit :=
  branch (Cost.lt a b) (fun _ => ret 1) (fun _ => ret 0)

def four (x y u v : ℕ) :=
  Cost.bind (before x u) fun a =>
  Cost.bind (before y u) fun b =>
  Cost.bind (before x v) fun c =>
  Cost.bind (before y v) fun d =>
  Cost.bind (Cost.fadd a b) fun e =>
  Cost.bind (Cost.fadd c d) fun f => Cost.fadd e f

def probe (read : Digit) (x y u v : ℕ) :=
  Cost.bind (read x) fun a =>
  Cost.bind (read y) fun b =>
  Cost.bind (read u) fun c =>
  Cost.bind (read v) fun d =>
  Cost.bind (four a b c d) ret

theorem checkedFour :
    Expr Bit (fun z : ℕ × ℕ × ℕ × ℕ => four z.1 z.2.1 z.2.2.1 z.2.2.2) := by
  certify_cost

theorem checkedProbe {E : Type} {f : E → Digit} {x y u v : E → ℕ}
    (h : RankReader Bit f) (hx : View Bit x) (hy : View Bit y) (hu : View Bit u)
    (hv : View Bit v) :
    Checked Bit (fun z => keep z (probe (f z) (x z) (y z) (u z) (v z))) := by
  have first := h.atIndex hx
  have second := (h.left (X := ℕ)).atIndex (.comp (.fst .arg) hy)
  have third := ((h.left (X := ℕ)).left (X := ℕ)).atIndex (.comp (.fst (.fst .arg)) hu)
  have fourth := (((h.left (X := ℕ)).left (X := ℕ)).left (X := ℕ)).atIndex
    (.comp (.fst (.fst (.fst .arg))) hv)
  let X := (((E × ℕ) × ℕ) × ℕ) × ℕ
  have proj : View Bit (fun z : X => (z.1.1.1.2,z.1.1.2,z.1.2,z.2)) := by certify_cost
  have out : Move Bit (fun z : X => z.1.1.1.1) := by certify_cost
  have last := checkedKeepValue (checkedFour.input proj)
  exact .pipe first (.pipe second (.pipe third (.pipe fourth (checkedKeepMove last out))))

theorem before_eq (a b : ℕ) : before a b = (cmp false a b,2) := by
  by_cases h : a < b <;> simp [before,branch,Cost.lt,h,cmp,ret]

theorem four_eq (x y u v : ℕ) :
    four x y u v = ((cmp false x u + cmp false y u) + (cmp false x v + cmp false y v),17) := by
  simp only [four,before_eq,Cost.bind,Cost.fadd]

theorem probe_spec {L c x y u v : ℕ} {f : Digit} {rank : ℕ → ℕ}
    (h : ReadsRank L c f rank) (hx : x < L) (hy : y < L) (hu : u < L) (hv : v < L) :
    let z := probe f x y u v
    z.1 = coord rank x y u v ∧ z.2 ≤ 22+4*c := by
  simp only [probe,Cost.bind,h.value _ hx,h.value _ hy,h.value _ hu,h.value _ hv,
    four_eq,ret,coord]
  have := h.price _ hx
  have := h.price _ hy
  have := h.price _ hu
  have := h.price _ hv
  exact ⟨trivial,by omega⟩

end GMP.Tour
