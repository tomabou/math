import NR53.ReelBasic

/-! A right fold over a family of typed lists. Only the encoded entries are read, and step time can depend on the processed suffix. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Reel
open Finset
variable {V X Y F Z : Type} [Field F] [DecidableEq F]
    {I : Type*} {T : I → ℝ}
    {x : X} {e : V → X} {u v : List V} {p : V}
variable {D : I → Type} {l : ∀ i, List (D i)} {f : ∀ i, D i → X}
    {a : I → Z} {r : ∀ i, List (D i) → Y} {d : I → X} {U : I → ℕ → ℝ}

abbrev Place (l : ∀ i, List (D i)) := Tick (fun i => (l i).length)

theorem pos (j : Place l) : j.2.val < (l j.1).reverse.length := by
  rw [List.length_reverse];exact j.2.isLt

def current (j : Place l) : D j.1 := (l j.1).reverse[j.2.val]'(pos j)
def back (j : Place l) := suffix (l j.1) j.2.val

theorem current_mem (j : Place l) : current j ∈ l j.1 :=
  List.mem_reverse.mp (List.getElem_mem (pos j))

theorem fold (h : Budget T) (lows : ∀ i j, j < (l i).length → 1 ≤ U i j)
    (k : ℕ) (total : ∀ i, ∑ j ∈ range (l i).length, U i j ≤ k*T i)
    (data : Paid F a (fun i => image (d i) (f i) (l i)) T)
    (start : Paid F a (fun i => r i []) T)
    (step : Paid F (fun j : Place l => (a j.1,f j.1 (current j),r j.1 (back j)))
      (fun j => r j.1 (current j :: back j)) (fun j => U j.1 j.2.val)) :
    Paid F a (fun i => r i (l i)) T := by
  let b := fun i => (a i,image (d i) (f i) (l i))
  let m := fun i => (l i).length
  let s := fun i j => r i (suffix (l i) j)
  apply (Paid.input.pair data).seq
  suffices out : Paid F b (fun i => s i (m i)) T by
    exact out.congr (fun i => by simp [s,m])
  apply Paid.amortized h lows k total Paid.input.snd.fst (Paid.input.fst.seq start)
  let w := Fixed.var (F := F) (X := ((Z × Data X) × ℕ) × Y)
  let x := fun j : Place l => ((b j.1,j.2.val),s j.1 j.2.val)
  have t : Paid F x (fun j => (a j.1,f j.1 (current j),r j.1 (back j)))
      (fun j => U j.1 j.2.val) := by
    apply ((w.fst.fst.fst.pair ((w.fst.fst.snd.snd.get w.fst.snd).pair w.snd)).paid
      x (fun j => lows _ _ j.2.isLt)).congr
    intro j
    exact congrArg (fun z => (a j.1,z,r j.1 (back j))) (reverse_at (pos j))
  exact (t.seq step).congr (fun j => by unfold s;rw [suffix_step _ (pos j)];rfl)

/-! Linear right folds and direct-address grouping of outgoing records. -/
theorem linear (h : Budget T) (cap : ∀ i, ((l i).length:ℝ) ≤ T i)
    (data : Paid F a (fun i => image (d i) (f i) (l i)) T)
    (start : Paid F a (fun i => r i []) T)
    (step : Paid F (fun j : Place l => (a j.1,f j.1 (current j),r j.1 (back j)))
      (fun j => r j.1 (current j :: back j)) (fun _ => 1)) :
    Paid F a (fun i => r i (l i)) T :=
  fold (U := fun _ _ => 1) h (fun _ _ _ => le_rfl) 1 (by simpa using cap) data start step

def group (x : X) (e : V → X) (key : X → ℕ) (u : List V) (j : ℕ) :=
  image x e (u.filter (fun p => decide (key (e p) = j)))

theorem group_cons {key : X → ℕ} :
    group x e key (p::u) =
      store (group x e key u) (key (e p)) (push (e p) (group x e key u (key (e p)))) := by
  funext j
  by_cases q : j = key (e p)
  · subst j;simp [group,image_cons]
  · rw [store_other _ _ q]
    simp [group,Ne.symm q]

theorem paid_group (h : Budget T) (cap : ∀ i, ((l i).length:ℝ) ≤ T i)
    (data : Paid F a (fun i => image (d i) (f i) (l i)) T)
    (z : Paid F a d T) {key : X → ℕ} (k : Fixed F key) :
    Paid F a (fun i => group (d i) (f i) key (l i)) T := by
  have start : Paid F a (fun i => group (d i) (f i) key []) T :=
    (z.thenFixed (fixed_nil Fixed.var).empty h).congr (fun i => by funext; simp [group])
  apply linear (r := fun i => group (d i) (f i) key) h cap data start
  let v := Fixed.var (F := F) (X := Z × X × Mem (Data X))
  have u := v.snd.fst.seq k
  apply ((v.snd.snd.put u (fixed_push v.snd.fst (v.snd.snd.get u))).paid _ (fun _ => le_rfl)).congr
  intro j
  exact group_cons.symm

end NR53.Reel
