import Rank2.Formula

/-! Compilation of one level of a block multiplication. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.MM
open Run Code

abbrev Args (I J S : Type) := Both (Mat I S) (Mat S J)
abbrev Product (I J S : Type) := Code (Args I J S) (Mat I J)

variable {I J S : Type} {w w' H H' : ℕ}

/-- The running time w includes all reads and stores. H is an additive
allowance on top of the two input exponents. The *output* scale, as well as
the peak during evaluation, is bounded. -/
def Valid [Fintype S] (p : Product I J S) (w H : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [DecidableEq K] (g : Gauge K) {d e : K} {b c : ℕ}
    {A : Matrix I S K} {B : Matrix S J K}, Panel g d b A → Panel g e c B →
    Reads g p (A,B) (A*B) w (b+c+H+2) ∧ Panel g (d*e) (b+c+H) (A*B)

theorem Valid.weaken [Fintype S] {p : Product I J S}
    (hp : Valid p w H) (hw : w ≤ w') (hH : H ≤ H') : Valid p w' H' := by
  intro K _ _ g d e b c A B ha hb
  obtain ⟨hr,ho⟩ := hp _ g ha hb
  exact ⟨hr.weaken hw (by omega), ho.mono (by omega)⟩

def base : Product Unit Unit Unit :=
  matrix fun _ _ => mul (get .fst () ()) (get .snd () ())

theorem base_valid : Valid base 13 0 := by
  intro K _ _ g d e b c A B ha hb
  have hA : Reads g (.fst : Code (Args Unit Unit Unit) _) (A,B) A 0 (b+2) :=
    ⟨rfl,le_rfl,Nat.zero_le _⟩
  have hB : Reads g (.snd : Code (Args Unit Unit Unit) _) (A,B) B 0 (c+2) :=
    ⟨rfl,le_rfl,Nat.zero_le _⟩
  have h := (get_computes () () hA ha).mul (get_computes () () hB hb)
  have hde := mul_ne_zero ha.pos hb.pos
  have he : ValidScale g (b+c) (d*e) := ha.bound.mul hb.bound
  rw [Nat.add_zero]
  apply matrix_computes hde he (w := 9)
  intro u v
  simpa [Matrix.mul_apply] using h

namespace Formula
variable {i j k r L : ℕ} {W : Wire}
  [Fintype I] [Fintype J] [Fintype S]
  {K : Type} [Field K] [DecidableEq K] {g : Gauge K} {d e : K} {b c : ℕ}

def mixCode {i j : ℕ} (u : Cell i j → ℤ) (p : Code W (Mat (Fin i × I) (Fin j × J))) :
    Code W (Mat I J) :=
  matrix fun a b => linear u fun x => get p (x.1,a) (x.2,b)

def mixWork (L n m a : ℕ) := matCost n m (linCost 4 L a)

def mixHeight (L a : ℕ) := L+1+a

theorem mix_meets {p : Code W (Mat (Fin i × I) (Fin j × J))}
    {M : Matrix (Fin i × I) (Fin j × J) K} {x : W K}
    {u : Cell i j → ℤ} (hu : ∀ t, (u t).natAbs ≤ L)
    (hp : Reads g p x M 0 (b+2)) (hm : Panel g d b M) :
    Reads g (mixCode u p) x (mix u M) (mixWork L (Fintype.card I) (Fintype.card J) (i*j))
      (b+mixHeight L (i*j)+2) ∧ Panel g d (b+mixHeight L (i*j)) (mix u M) := by
  apply matrix_computes hm.pos
    (hm.bound.mono (Nat.le_add_right ..))
  intro a b'
  simpa only [mix, Matrix.of_apply, mixHeight, Nat.add_assoc, Cell, Fintype.card_prod,
    Fintype.card_fin] using
    linear_computes u hu hm.pos hm.bound
      (fun t => get_computes (t.1,a) (t.2,b') hp hm)

def joinCode (F : Formula i j k r) (I J : Type) [Fintype I] [Fintype J] :
    Code (Table (Fin r) (Mat I J)) (Mat (Fin i × I) (Fin j × J)) :=
  matrix fun u v => linear (fun l => F.c l (u.1,v.1))
    (fun l => get (atIdx .arg l) u.2 v.2)

def joinWork (L n m r : ℕ) := matCost n m (linCost 6 L r)

theorem join_meets {F : Formula i j k r} {P : Fin r → Matrix I J K}
    (hc : ∀ l z, (F.c l z).natAbs ≤ L)
    (hd : d ≠ 0) (hb : ValidScale g b d) (hp : ∀ l, Panel g d b (P l)) :
    Reads g (F.joinCode I J) (fun l a b => P l a b) (F.join P)
      (joinWork L (i * Fintype.card I) (j * Fintype.card J) r) (b+mixHeight L r+2) ∧
    Panel g d (b+mixHeight L r) (F.join P) := by
  rw [show i * Fintype.card I = Fintype.card (Fin i × I) by simp,
      show j * Fintype.card J = Fintype.card (Fin j × J) by simp]
  apply matrix_computes hd
    (hb.mono (Nat.le_add_right ..))
  intro u v
  have hr (l : Fin r) :
      Reads g (atIdx (.arg : Code (Table (Fin r) (Mat I J)) _) l)
        (fun l a b => P l a b) (P l) 2 (b+2) :=
    ⟨rfl,le_rfl,Nat.zero_le _⟩
  simpa only [join, Matrix.of_apply, mixHeight, Nat.add_assoc, Fintype.card_fin] using
    linear_computes (fun l => F.c l (u.1,v.1)) (fun l => hc l (u.1,v.1)) hd hb
      (fun l => get_computes u.2 v.2 (hr l) (hp l))


def oneBlock (F : Formula i j k r) (p : Product I J S) (l : Fin r) :
    Code (Args (Fin i × I) (Fin j × J) (Fin k × S)) (Mat I J) :=
  (.pair (mixCode (F.a l) .fst) (mixCode (F.b l) .snd) :
    Code (Args (Fin i × I) (Fin j × J) (Fin k × S)) (Args I J S)).seq p

def expand (F : Formula i j k r) (p : Product I J S) :
    Product (Fin i × I) (Fin j × J) (Fin k × S) :=
  (tab (F.oneBlock p)).seq (F.joinCode I J)

def oneWork (i j k L n m s w : ℕ) :=
  (mixWork L n s (i*k) + mixWork L s m (k*j)) + w

def oneHeight (i j k L H : ℕ) :=
  mixHeight L (i*k) + mixHeight L (k*j) + H

def expandWork (i j k r L n m s w : ℕ) :=
  r*(oneWork i j k L n m s w + 2) + joinWork L (i*n) (j*m) r

def extra (i j k r L : ℕ) :=
  oneHeight i j k L 0 + mixHeight L r

variable {F : Formula i j k r} {p : Product I J S}

theorem oneBlock_meets (hf : F.Bounded L) (hp : Valid p w H) (l : Fin r)
    {A : Matrix (Fin i × I) (Fin k × S) K} {B : Matrix (Fin k × S) (Fin j × J) K}
    (ha : Panel g d b A) (hb : Panel g e c B) :
    Reads g (F.oneBlock p l) (A,B) (mix (F.a l) A * mix (F.b l) B)
      (oneWork i j k L (Fintype.card I) (Fintype.card J) (Fintype.card S) w)
        (b+c+oneHeight i j k L H+2) ∧
    Panel g (d*e) (b+c+oneHeight i j k L H) (mix (F.a l) A * mix (F.b l) B) := by
  let W := Args (Fin i × I) (Fin j × J) (Fin k × S)
  have hA : Reads g (.fst : Code W _) (A,B) A 0 (b+2) :=
    ⟨rfl,le_rfl,Nat.zero_le _⟩
  have hB : Reads g (.snd : Code W _) (A,B) B 0 (c+2) :=
    ⟨rfl,le_rfl,Nat.zero_le _⟩
  obtain ⟨hu,hmu⟩ := mix_meets (hf.1 l) hA ha
  obtain ⟨hv,hmv⟩ := mix_meets (hf.2.1 l) hB hb
  obtain ⟨hm,hmm⟩ := hp _ g hmu hmv
  refine ⟨?_,hmm.mono (by unfold oneHeight; omega)⟩
  unfold Reads at hu hv hm ⊢
  exact (seq_meets (pair_meets hu hv) hm).weaken le_rfl (by unfold oneHeight; omega)

theorem valid_expand (hf : F.Bounded L) (hp : Valid p w H) :
    Valid (F.expand p) (expandWork i j k r L (Fintype.card I) (Fintype.card J)
      (Fintype.card S) w) (H + extra i j k r L) := by
  intro K _ _ g d e b c A B ha hb
  have hl := fun l => oneBlock_meets hf hp l ha hb
  let P := fun l => mix (F.a l) A * mix (F.b l) B
  have hd := mul_ne_zero ha.pos hb.pos
  have hde : ValidScale g (b+c+oneHeight i j k L H) (d*e) :=
      (ha.bound.mul hb.bound).mono (Nat.le_add_right ..)
  obtain ⟨hr,hm⟩ := join_meets (P := P) hf.2.2 hd hde (fun l => (hl l).2)
  have hh := Code.tab_meets (p := F.oneBlock p) (v := fun l a b => P l a b)
    (fun l => (hl l).1)
  rw [Fintype.card_fin] at hh
  change Reads _ _ _ _ _ _ ∧ Panel _ _ _ _
  rw [← F.multiply A B]
  refine ⟨?_, hm.mono (by unfold extra oneHeight; omega)⟩
  unfold Reads at hr ⊢
  exact (seq_meets hh hr).weaken le_rfl (by unfold extra oneHeight; omega)

end Formula
end Rank2.MM
