import NR53.ReelRemap

/-! Writing a named value to every listed address. Equal names may be repeated when the requested value agrees. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Reel
open Finset
variable {V X Y F Z : Type} [Field F] [DecidableEq F]
    {I : Type*} {T : I → ℝ}
    {x : X} {e : V → X} {u v : List V} {p : V}

variable {D : I → Type} {l : ∀ i, List (D i)} {f : ∀ i, D i → X}
    {a : I → Z} {r : ∀ i, List (D i) → Y} {d : I → X} {U : I → ℕ → ℝ}

def scatter (z : Y) (atAddr : V → ℕ) (value : V → Y) : List V → Mem Y
  | [] => fun _ => z
  | v :: l => store (scatter z atAddr value l) (atAddr v) (value v)

theorem scatter_get {z : Y} {b : V → ℕ} {g : V → Y} {j : ℕ} {a : Y}
    (mem : ∃ v ∈ u, b v = j) (ok : ∀ v ∈ u, b v = j → g v = a) :
    scatter z b g u j = a := by
  induction u with
  | nil => simp at mem
  | cons v l ih =>
    by_cases h : b v = j
    · rw [scatter,h,store_same,ok v List.mem_cons_self h]
    rw [scatter,store_other _ _ (Ne.symm h)]
    apply ih _ (fun x m => ok x (List.mem_cons_of_mem _ m))
    obtain ⟨w,m,e⟩ := mem
    exact ⟨w,(List.mem_cons.mp m).resolve_left (by rintro rfl;contradiction),e⟩

theorem paid_scatter {b : ∀ i, D i → ℕ} {g : ∀ i, D i → Y} {z : Y}
    {idx : Z × X → ℕ} {val : Z × X → Y}
    (h : Budget T) (cap : ∀ i, ((l i).length:ℝ) ≤ T i)
    (data : Paid F a (fun i => image (d i) (f i) (l i)) T)
    (zero : Fixed F (fun _ : Z => z)) (key : Fixed F idx) (get : Fixed F val)
    (addr : ∀ i p, p ∈ l i → idx (a i,f i p) = b i p)
    (spec : ∀ i p, p ∈ l i → val (a i,f i p) = g i p) :
    Paid F a (fun i => scatter z (b i) (g i) (l i)) T := by
  apply linear (r := fun i => scatter z (b i) (g i)) h cap data (zero.empty.paid _ h)
  let w := Fixed.var (F := F) (X := Z × X × Mem Y)
  let x := w.fst.pair w.snd.fst
  apply ((w.snd.snd.put (x.seq key) (x.seq get)).paid _ (fun _ => le_rfl)).congr
  intro j
  rw [scatter,addr _ _ (current_mem j),spec _ _ (current_mem j)]

end NR53.Reel
