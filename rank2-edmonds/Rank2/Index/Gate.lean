import Rank2.Index.Pivot

/-! All arithmetic, labels and dictionary accesses for joining two nodes. -/

set_option autoImplicit false
noncomputable section
namespace Rank2.Keys
open Matrix Run Code Polynomial Internal Local
variable {n d w u v h b m l r : ℕ} {K I J : Type} [Field K] [DecidableEq K]
    {g : Gauge K} {P Q : ℕ[X]} {z : Fin d → K}

abbrev Names (n : ℕ) := Both (Ids n) (Dict n)

def trifold (n : ℕ) : Code (Both (Both (Ids n) (Ids n)) (Pairs n)) (Names n) :=
  .keep (.seq .snd (fuse n)) <|
    .keep (.seq (.pair (.seq .fst .fst) (.seq .snd .snd)) (fuse n)) <|
      .seq (.pair (.pair (.seq (.seq .fst .snd) .fst) (.seq .snd .fst)) (.seq .snd .snd)) (fuse n)

theorem trifold_ok (g : Gauge K) (l r f t : Fin n → Fin n) (L : Fin n → Fin n → Fin n) :
    ∃ k M, Cost g (trifold n) ((l,r),(f,t),L) (k,M) (n*54) 0 ∧
      ∀ i j, k i = k j ↔ (f i = f j ∧ t i = t j) ∧ (l i = l j ∧ r i = r j) := by
  obtain ⟨s,S,hs,es⟩ := fuse_ok g f t L
  obtain ⟨v,V,hv,ev⟩ := fuse_ok g l r S
  obtain ⟨k,M,hk,ek⟩ := fuse_ok g s v V
  let W := Both (Both (Ids n) (Ids n)) (Pairs n)
  let X : W K := ((l,r),(f,t),L)
  have h₁ : Cost g (.snd : Code W (Pairs n)) X ((f,t),L) 0 0 :=
    ⟨⟨rfl,le_rfl,le_rfl⟩,⟨fun _ => trivial,fun _ => trivial⟩,fun _ _ => trivial⟩
  have h₂ : Cost g (.pair (.seq .fst .fst) (.seq .snd .snd) : Code (Both W (Names n)) (Pairs n))
      (X,s,S) ((l,r),S) 0 0 :=
    ⟨⟨rfl,le_rfl,le_rfl⟩,⟨fun _ => trivial,fun _ => trivial⟩,fun _ _ => trivial⟩
  have h₃ : Cost g (.pair (.pair (.seq (.seq .fst .snd) .fst) (.seq .snd .fst)) (.seq .snd .snd) :
      Code (Both (Both W (Names n)) (Names n)) (Pairs n)) ((X,s,S),v,V) ((s,v),V) 0 0 :=
    ⟨⟨rfl,le_rfl,le_rfl⟩,⟨fun _ => trivial,fun _ => trivial⟩,fun _ _ => trivial⟩
  refine ⟨k,M,((h₁.seq hs).keep ((h₂.seq hv).keep (h₃.seq hk))).weaken (by omega) le_rfl,?_⟩
  exact fun i j => (ek i j).trans (and_congr (es i j) (ev i j))

def gate (a : Fast.Labels d n) : Code (Gate d n) (Both (Node n) (Dict n)) :=
  let f : Code (Gate d n) (Ids n) := .seq (.seq .snd .fst) .snd
  let t : Code (Gate d n) (Ids n) := .seq (.seq .snd .snd) .snd
  let k := .seq (.pair (.pair (tag a true) (tag a false)) (.pair (.pair f t) (.seq .fst .snd))) (trifold n)
  .keep k (.pair (.pair (.seq .fst (.tab (pivot d))) (.seq .snd .fst)) (.seq .snd .snd))

variable {p q : Fin n → K} {f t : Fin n → Fin n} {L : Fin n → Fin n → Fin n}

theorem gate_ok {a : Fast.Labels d n} (ha : Fast.LabelsOK a w P) (hz : Stage.Alphabet g h z)
    (hp : Stage.Bounded g h p) (hq : Stage.Bounded g h q) :
    ∃ k M, Cost g (gate a) ((z,L),(p,f),(q,t)) (((fun i => pick (p i) (q i)),k),M)
      (n*86+2*w) (bump P n h) ∧ Glue p q f t k ∧
      Stage.Bounded g h (fun i => pick (p i) (q i)) := by
  obtain ⟨l,hl,el⟩ := tag_ok (L:=L) (f:=f) (t:=t) ha hz hp hq true
  obtain ⟨r,hr,er⟩ := tag_ok (L:=L) (f:=f) (t:=t) ha hz hp hq false
  obtain ⟨k,M,hk,ek⟩ := trifold_ok g l r f t L
  let X : Gate d n K := ((z,L),(p,f),(q,t))
  have hi : Cost g (.pair (.pair (.seq (.seq .snd .fst) .snd) (.seq (.seq .snd .snd) .snd))
      (.seq .fst .snd) : Code (Gate d n) (Pairs n)) X ((f,t),L) 0 0 :=
    ⟨⟨rfl,le_rfl,le_rfl⟩,⟨fun _ => trivial,fun _ => trivial⟩,fun _ _ => trivial⟩
  have hh : Cost g (.fst : Code (Both (Gate d n) (Names n)) (Gate d n)) (X,k,M) X 0 h :=
    ⟨⟨rfl,le_rfl,Nat.zero_le _⟩,⟨hz.2,fun _ _ => trivial⟩,(both_ok z L f t hp hq).low⟩
  have hu : Cost g (.snd : Code (Both (Gate d n) (Names n)) (Names n)) (X,k,M) (k,M) 0 0 :=
    ⟨⟨rfl,le_rfl,le_rfl⟩,hk.low⟩
  have hv := Cost.table (fun i => pivot_ok (z:=z) (L:=L) (f:=f) (t:=t) hp hq i)
  rw [Fintype.card_fin] at hv
  have hx := (((hl.pair hr).pair hi).seq hk).keep (((hh.seq hv).pair hu.left).pair hu.right)
  refine ⟨k,M,hx.weaken (by omega) (by unfold bump; omega),?_,hv.low⟩
  exact fun i j => (ek i j).trans (and_congr Iff.rfl (and_congr (el i j) (er i j)))

end Rank2.Keys
