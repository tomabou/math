import Rank2.History.Cache
import Rank2.Reduce.Gather

/-! Build the cache once and copy only one point per write. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Local.History
open Matrix Transfer Pencil Reach Run Polynomial Forest
variable {m k d w b h n r i j : ℕ} {K : Type} [Field K] {S P : Area m}
namespace Shelf
variable {a a' a'' : Shelf m k} {t : Handle m} {c : Cell m k} {Y : Archive k}
open Internal (Mid Cost Low)
variable {g : Gauge K} {N : ℕ} {B : Mid m K} {D : EntryTable m 2 K}
open Code
variable [DecidableEq K] {v : Cache k N K} {z : Values k K} {u : Fin d → K} {A₀ : Wire}

def start (A : Wire) (k N : ℕ) : Code A (Cache k N) :=
  .keep (.pair (.tab fun _ => .lit false) (.matrix fun _ _ => .lit false) :
    Code A (Values k)) (.tab fun _ => .snd)

def initW (k N : ℕ) := slots k*3+14+(N+1)*2

theorem start_ok (g : Gauge K) (e : A₀ K) (k N : ℕ) :
    Cost g (start A₀ k N) e (zeros k N K) (initW k N) 2 := by
  have hx : Cost g (.tab (fun _ => .lit false) : Code A₀ (Point (slots k))) e (0 : Fin (slots k) → K)
      (Fintype.card (Fin (slots k))*(1+2)) 2 :=
    Cost.table fun _ => Cost.lit g e false
  have hv : Cost g (.matrix (fun _ _ => .lit false) : Code A₀ (Mat (Fin 2) Unit))
      e (0 : Probe 2 K) (matCost (Fintype.card (Fin 2)) (Fintype.card Unit) 1) 2 :=
    Cost.matrix fun _ _ => Cost.lit g e false
  have hp := (hx.pair hv).weaken le_rfl (max_le le_rfl le_rfl)
  have hi := hp.keep (Cost.table fun _ : Fin (N+1) => Cost.snd e hp.low)
  refine hi.weaken ?_ (max_le le_rfl le_rfl)
  simp only [initW,matCost,Fintype.card_fin,Fintype.card_unit]
  omega

abbrev Source (d m : ℕ) := Both (Point d)
  (Both (Mat (Line m) (Line m)) (Mat (Line m) (Fin 2)))

abbrev Input (d m k N : ℕ) := Both (Source d m) (Cache k N)

def copy (s : Layout m (slots k)) (i d N : ℕ) : Code (Input d m k N) (Values k) :=
  let r : Code (Input d m k N) (Values k) := .atIdx .snd (pos N i)
  .pair (.tab fun j => if s.slot j = none then .lit false else .atIdx (.seq r .fst) j)
    (.seq r .snd)

theorem copy_ok {s : Layout m (slots k)} {i : ℕ}
    (e : Source d m K) (v : Cache k N K) :
    Meets ((copy s i d N).run (height g) (e,v))
      (s.clean (v (pos N i)).1,(v (pos N i)).2) (slots k*6+2) 2 := by
  have hr := Code.atIdx_meets (pos N i) (show Meets ((.snd :
      Code (Input d m k N) (Cache k N)).run (height g) (e,v)) v 0 0 from ⟨rfl,le_rfl,le_rfl⟩)
  have hl := Code.seq_meets hr (show Meets ((.fst : Code (Values k) (Point (slots k))).run
      (height g) (v (pos N i))) (v (pos N i)).1 0 0 from ⟨rfl,le_rfl,le_rfl⟩)
  have hy := Code.seq_meets hr (show Meets ((.snd : Code (Values k) (Mat (Fin 2) Unit)).run
      (height g) (v (pos N i))) (v (pos N i)).2 0 0 from ⟨rfl,le_rfl,le_rfl⟩)
  refine (Code.pair_meets (Code.tab_meets (w:=4) (b:=2) ?_) hy).weaken ?_ (by decide)
  swap
  · rw [Fintype.card_fin]
  intro j
  simp only [Layout.clean]
  split
  · exact (Cost.lit g (A:=Input d m k N) (e,v) false).run.weaken (by decide) le_rfl
  · exact (Code.atIdx_meets _ hl).weaken le_rfl (by decide)

end Shelf
end Rank2.Local.History
