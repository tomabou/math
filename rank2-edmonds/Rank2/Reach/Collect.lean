import Rank2.Reach.Probe

/-! A fixed-length loop constructs the test matrix and all sample points. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Reach
open Matrix Transfer Pencil Run Polynomial

variable {m d w : ℕ} {K I J : Type} [Field K]
variable {F : Type} [Field F] {A : Matrix (Line m) (Line m) K} {B : Matrix (Line m) (Line m) K}
  {D : Matrix (Line m) J K} {x y : Fin m → K}
local notation "T" => Line m
open Internal
open Code Elim
variable {G b h n p t r v : ℕ} [DecidableEq K] {g : Gauge K}
  {z : Fin d → K} {P Q : ℕ[X]}
variable {kit : Tools d m} [Fintype J] [Online.Address J]
variable {Y Z : Matrix (Line m) (Line m) K} {U : Matrix (Line m) Unit K}
    {k : Line m} {f : Line m → Fin m → K}

def fill (kit : Tools d m) (J : Type) [Fintype J] [Online.Address J] : List T → Build d m J
  | [] => blank d m J
  | k :: l => (fill kit J l).keep (next kit J k)

def collect (kit : Tools d m) (J : Type) [Fintype J] [Online.Address J] := fill kit J (Online.ordered Finset.univ)

theorem fill_ok (hk : Fits kit w G P Q) (hz : Stage.Alphabet g h z)
    (hb : Small g h B) (hd : Small g h D) (hj : Fintype.card J ≤ dim m)
    (l : List T) (hl : l.Nodup) :
    ∃ (Y : Matrix T T K) (f : T → Fin m → K),
      Cost g (fill kit J l) (z,B,D) (Y,f) (2*w+l.length*nextW m w) (nextH P Q d m G h) ∧
      Low g (memoryH m G h) (State m) (Y,f) ∧ Samples B D Y f ∧
      (∀ i, i ∉ l → Y.col i = 0) ∧ (TestMatrix B D Y ∨ l.length ≤ Y.rank) := by
  induction l with
  | nil =>
    have ha := blank_ok (d:=d) (J:=J) hk.size g (z,B,D)
    have hh : 2 ≤ memoryH m G h := by unfold memoryH; omega
    refine ⟨0,0,ha.weaken (Nat.le_add_right ..) ?_,ha.low.mono hh,
      fun i => ⟨origin_regular _,Or.inl rfl⟩,fun _ _ => rfl,Or.inr (Nat.zero_le _)⟩
    unfold nextH; dsimp; omega
  | cons k l ih =>
    obtain ⟨hk',hl'⟩ := List.nodup_cons.mp hl
    obtain ⟨Y,f,h₁,h₂,hs,h₃,h₄⟩ := ih hl'
    obtain ⟨r,R,y,U,hn,hu,hr,he⟩ := next_ok hk hz hb hd hj h₂ k
    refine ⟨_,_,(h₁.keep hn).weaken ?_ (max_le le_rfl le_rfl),hu,
      samples_put hs he k,?_,progress hs (h₃ k hk') hr he h₄⟩
    · rw [List.length_cons,Nat.add_mul l.length,one_mul,Nat.add_assoc]
    · intro i hi
      have e : i ≠ k ∧ i ∉ l := by simpa using hi
      rw [put_ne e.1,h₃ i e.2]

def totalW (m w : ℕ) := 2*w+m*2*nextW m w
def totalH (P Q : ℕ[X]) (d m G h : ℕ) := nextH P Q d m G h + memoryH m G h

theorem collect_ok (hk : Fits kit w G P Q) (hz : Stage.Alphabet g h z)
    (hb : Small g h B) (hd : Small g h D) (hj : Fintype.card J ≤ dim m) :
    ∃ (Y : Matrix T T K) (f : T → Fin m → K),
      Cost g (collect kit J) (z,B,D) (Y,f) (totalW m w) (totalH P Q d m G h) ∧
      TestMatrix B D Y ∧ Samples B D Y f := by
  obtain ⟨Y,f,hh,_,hs,_,ht⟩ := fill_ok hk hz hb hd hj (Online.ordered Finset.univ) (Online.nodup_ordered _)
  rw [Online.length_ordered,Finset.card_univ] at ht hh
  rw [line_size] at hh
  exact ⟨Y,f,hh.weaken le_rfl (Nat.le_add_right ..),ht.elim id (full hs),hs⟩

theorem finds (hk : Fits kit w G P Q) (hj : Fintype.card J ≤ dim m)
    {H : ℕ[X]} (hh : ∀ h, totalH P Q d m G h ≤ H.eval (h+d+m)) :
    Finds (collect kit J) (totalW m w) H := by
  intro K _ _ g b h z B D hz hb hd
  have hz' : Stage.Alphabet g (b+h) z := ⟨hz.1,fun i => (hz.2 i).trans (by omega)⟩
  obtain ⟨Y,f,hc,ht,hs⟩ := collect_ok hk hz' (hb.mono (Nat.le_add_left ..))
    (hd.mono (Nat.le_add_left ..)) hj
  have hv := hc.weaken le_rfl (hh _)
  exact ⟨Y,f,hv.run,hv.low.1,hv.low.2,ht,hs⟩

end Rank2.Reach
