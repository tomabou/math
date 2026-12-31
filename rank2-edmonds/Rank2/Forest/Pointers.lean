import Rank2.Forest.Presentation
import Rank2.Forest.Decision

/-!
# Persistent nonzero coordinates
One entry of an actual terminal column is preserved at each live site.
A connected solver can therefore use an actual column directly, and
its failure certificate needs no probe conversion after a move.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Internal Circuit Duo Component Bundle Transfer Pencil
open scoped Classical

structure Pointers {m : ℕ} (D : Support m) (p : ℕ) where
  spot : ∀ i, D i = true → Fin 2 × Fin p

variable {m p k : ℕ} {K : Type} [Field K] {D B : Support m} {T : Tree B}
    {C : Mid m K} {R : EntryTable m p K} {v u : Probe p K} {b : Right m K}
    {σ : Fin k ↪ Fin m} {r : Pointers D p} {f : Fin p} {i : Fin m}

namespace Pointers

def Valid (r : Pointers D p) (R : EntryTable m p K) :=
  ∀ i hi, R (i,(r.spot i hi).1) (r.spot i hi).2 ≠ 0

def guards (r : Pointers D p) : List (Test (Key m (Channel p) Unit)) :=
  collect fun i : {j // D j = true} =>
    let a := r.spot i.val i.property
    [.single (entry (i.val,a.1) (.inl a.2))]

theorem clear_iff :
    Clear (Board.place C R v u).read r.guards ↔ r.Valid R := by
  simp only [guards,collect_clear,clear_cons,Test.value_single,entry_value,Circuit.clear_nil,
    and_true]
  exact ⟨fun h i hi => h ⟨i,hi⟩,fun h i => h i.val i.property⟩

theorem weight_le (r : Pointers D p) : weight r.guards ≤ 8*m := by
  refine (collect_weight (c := fun _ : {j // D j = true} => 8) ?_).trans ?_
  · intro i
    simp
  · simp only [Finset.sum_const,Finset.card_univ,Fintype.card_subtype,nsmul_eq_mul]
    rw [Nat.mul_comm _ 8]
    exact Nat.mul_le_mul_left _ (Charge.count_le _)

def column (r : Pointers D p) (T : Tree B) (h : Inside B D) :=
  (r.spot T.root (h _ T.mem)).2

theorem Valid.live (hr : r.Valid R) (hl : Live B b)
    (hb : OnLine B b (actual R)) (T : Tree B) (h : Inside B D) :
    Live B (actual R (r.column T h)) := by
  obtain ⟨x,hx⟩ := hb (r.column T h)
  have hn : x ≠ 0 := by
    intro he
    have hh := hx T.root T.mem
    rw [he,zero_smul] at hh
    exact hr _ (h _ T.mem)
      (congrArg (fun w : Vec K => w (r.spot T.root (h _ T.mem)).1 ()) hh)
  intro i hi
  rw [hx i hi]
  exact smul_ne_zero hn (hl _ hi)

end Pointers

namespace Component
open Internal.Bridge

structure Representative (T : Tree B) (C : Mid m K) (b : Right m K)
    (R : EntryTable m p K) (f : Fin p) : Prop where
  safe : Safe T C (actual R f)
  similar : Similar T C C b (actual R f)

theorem represent (hr : r.Valid R) (hs : Safe T C b)
    (hb : OnLine B b (actual R)) (h : Inside B D) :
    Representative T C b R (r.column T h) := by
  have hl := hr.live hs.live hb T h
  have hi := Similar.of_coherent T C (hb _) hl
  obtain ⟨x,hx,he⟩ := coherent_nonzero (T := T) hi.along (hl _ T.mem)
  exact ⟨⟨hl,oriented_rescale hs.edges hx he⟩,hi⟩

theorem cancel_scaled {a : Left m K} {x y : K} (hx : x ≠ 0) (hy : y ≠ 0)
    (hv : Vanishes (x • a) C (y • b) B 0) : Vanishes a C b B 0 := by
  let g := liftHom m K
  have he {I J : Type} (t : K) (A : Matrix I J K) :
      (t • A).map g = g t • A.map g := by
    ext i j
    simp only [Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,map_mul]
  have hx' : g x ≠ 0 := by rw [← map_zero g]; exact g.injective.ne hx
  have hy' : g y ≠ 0 := by rw [← map_zero g]; exact g.injective.ne hy
  rw [Vanishes,he,he,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,
    smul_eq_zero_iff_right hx',
    smul_eq_zero_iff_right hy'] at hv
  exact hv

theorem Representative.vanishes (hr : Representative T C b R f) (h : Covers σ B)
    (hv : Vanishes ((subTree T h).predicted (subB σ C) (subR σ (actual R f)))
      (subB σ C) (subR σ (actual R f)) (Support.all k) 0) (t : Fin m → K) :
    Vanishes (T.predicted C b) C b B t := by
  obtain ⟨x,hx,ha⟩ := hr.similar.predicted hr.safe.live
  obtain ⟨y,hy,hb⟩ := coherent_nonzero (T := T) hr.similar.along (hr.safe.live _ T.mem)
  have ha' : subL σ (T.predicted C (actual R f)) = x • subL σ (T.predicted C b) := by
    rw [ha]; rfl
  have hb' : subR σ (actual R f) = y • subR σ b := by
    ext ⟨i,j⟩ ⟨⟩
    exact congrArg (fun v : Vec K => v j ()) (hb _ (mem h i))
  rw [←predicted,ha',hb'] at hv
  apply vanished T C b h
  rw [←predicted]
  exact cancel_scaled hx hy hv

end Component
end Rank2.Forest
