import Rank2.Forest.ColumnSheet
import Rank2.Forest.CanvasRead

/-! Select precisely the real slots of every complementary basis.
Artificial unit columns do not generate any requests. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Code Run
open scoped Classical


namespace ColumnSheet

open Space

variable {m p : ℕ} {A D : Wire} {K I : Type} [Fintype I] [Field K] [DecidableEq K]
    {Y : Memory m p} {e : I → Line m}

def real (L : Frame.Labels I (Line m)) := Finset.univ.filter fun i => (L i).isLeft

def address (L : Frame.Labels I (Line m)) (e : I → Line m) (i : I) :=
  Sum.elim id e (L i)

theorem address_set (L : Frame.Labels I (Line m)) (e : I → Line m) :
    Finset.univ.image (fun i : ↥(real L) => address L e i.val) = Frame.columns L := by
  ext j
  rw [Frame.column_iff]
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    refine ⟨i.val,?_⟩
    have hi := (Finset.mem_filter.mp i.property).2
    unfold address
    cases h : L i.val with
    | inl => rfl
    | inr => rw [h] at hi; contradiction
  rintro ⟨i,hi⟩
  have hm : i ∈ real L := by simp [real,hi]
  exact Finset.mem_image.mpr ⟨⟨i,hm⟩,Finset.mem_univ _,by simp [address,hi]⟩

def extract (Y : Memory m p) (L : Frame.Labels I (Line m)) (e : I → Line m) :
    Select A (Finset (Line m)) :=
  (QueueOrder.filter (fun i => .flag (L i).isLeft) Finset.univ.toList).bind fun r =>
    requests Y (fun i : ↥r.toFinset => address L e i.val)

theorem extract_ok (g : Gauge K) (x : A K) (Y : Memory m p)
    (L : Frame.Labels I (Line m)) (e : I → Line m) :
    Selects g (extract Y L e) x (fun s => s = Meso.Cache.needs Y (Frame.columns L))
      (price m (Fintype.card I)) 0 := by
  have h := QueueOrder.filtered (q:=fun i => Code.flag (A:=A) (L i).isLeft)
    (g:=g) (x:=x) (w:=1) (e:=fun i => (L i).isLeft)
    (fun _ => ⟨rfl,le_rfl,le_rfl⟩) Finset.univ.toList
  rw [Finset.length_toList,Finset.card_univ] at h
  refine (h.bind (v:=28*width m*Fintype.card I) (b:=0) ?_).weaken ?_ le_rfl
  · rintro _ rfl
    have he : (Finset.univ.toList.filter fun i => (L i).isLeft).toFinset = real L := by
      ext i
      simp [real]
    rw [he,← address_set L e]
    exact (requests_ok g x Y _).weaken (Nat.mul_le_mul_left _ (Fintype.card_coe (real L) |>.le.trans
      (Finset.card_le_univ _))) le_rfl
  have h₀ : Fintype.card I ≤ width m * Fintype.card I :=
    Nat.le_mul_of_pos_left _ (by unfold width; omega)
  unfold price
  ring_nf at h₀ ⊢
  omega

def sheet (l : Stands D Y e) : Layout Y := fun i => Canvas.requested l (some i)

def gather (l : Stands D Y e) : Select A (Layout Y) :=
  Flow.collect fun i => extract Y (l i).labels fun t => e t.val

theorem gather_ok (g : Gauge K) (x : A K) (l : Stands D Y e) :
    Selects g (gather l) x (fun u => u = sheet l) (price m (Fintype.card I)) 0 := by
  have h := Selects.collect (U:=fun i S => S = sheet l i)
    (v:=fun i => price m (Fintype.card (Slots (Y.forest.set i) e)))
    (F:=fun i => extract Y (l i).labels (fun t => e t.val))
    (fun i => extract_ok g x Y (l i).labels fun t => e t.val)
  refine (h.change fun _ ht => funext ht).weaken ?_ le_rfl
  unfold price
  rw [← Finset.mul_sum]
  exact Nat.mul_le_mul_left _ (total_bound _ _ Y.cover.apart)

end ColumnSheet
end Rank2.Forest
