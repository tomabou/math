import Rank2.Internal.Exact

/-! Find one triangle from the three prescribed binary relations or
certify that no such triangle exists. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.BoolMM
open Code Run Cut Frag

abbrev Triple (m : ℕ) := Both (AddrV m) (Both (AddrV m) (AddrV m))
abbrev Result (m : ℕ) := Both Flag (Triple m)
abbrev Three (m : ℕ) := Both (request m) (Edges m)
abbrev Loaded (m : ℕ) := Both (Three m) (Edges m)
abbrev Test (m : ℕ) := Fin m → Fin m → Fin m → Prop

variable {m w h W H : ℕ} {K : Type} [Field K] [DecidableEq K] {A : Wire} {x : A K}
    {g : Gauge K} {E F G : Relation m} {q : Product m} {T U : Test m}

def Found (T : Test m) (y : Bool × Fin m × Fin m × Fin m) :=
  (y.1 = true → T y.2.1 y.2.2.1 y.2.2.2) ∧ (y.1 = false → ∀ i t j, ¬ T i t j)

def targets (E F G : Relation m) (i t j : Fin m) := E i t ∧ F t j ∧ G i j

def word (b : Bool) (i t j : Fin m) : Code A (Result m) :=
  .pair (.flag b) (.pair (.addr i) (.pair (.addr t) (.addr j)))

theorem word_ok (g : Gauge K) (x : A K) (b : Bool) (i t j : Fin m) :
    Cost g (word b i t j) x (b,i,t,j) 4 0 :=
  (Cost.flag g x b).pair ((Cost.addr g x i).pair ((Cost.addr g x t).pair (Cost.addr g x j)))

def recover (i j : Fin m) : Code (Loaded m) (Result m) :=
  let r : Code (Loaded m) (request m) := .seq (.seq .arg .fst) .fst
  seek (fun t => both (.atIdx (.atIdx (.seq r .fst) i) t) (.atIdx (.atIdx (.seq r .snd) t) j))
    (fun t => word true i t j) (word false i i j)

def load (E F G : Relation m) : Loaded m K :=
  (((Scc.bits E,Scc.bits F),Scc.bits G),Scc.bits (paths E F))

theorem recover_ok (g : Gauge K) (i j : Fin m) (hp : paths E F i j) (hg : G i j) :
    Yields g (recover i j) (load E F G) (Found (targets E F G)) (m*11+4) 0 := by
  have ha := Peek.arg (A := Loaded m) g (load E F G)
  have hb := ha.left.left
  have hc := hb.left.cost (small _ E)
  have hd := hb.right.cost (small _ F)
  unfold recover
  have h := Yields.seek (q := fun t => word true i t j) (r := word false i i j)
    (R := Found (targets E F G)) (w' := 4) (fun t => (entry hc i t).both (entry hd t j))
    (fun t ht => ⟨_,word_ok ..,fun _ => ⟨ht.1,ht.2,hg⟩,by simp⟩)
    (fun hn => by obtain ⟨t,ht⟩ := hp; exact False.elim (hn _ ht))
  rw [Fintype.card_fin] at h; exact h

def choose (o : Fin m) : Code (Loaded m) (Result m) :=
  seek (fun a : Fin m × Fin m =>
    both (.atIdx (.atIdx (.seq .arg .snd) a.1) a.2) (.atIdx (.atIdx (.seq (.seq .arg .fst) .snd) a.1) a.2))
    (fun a => recover a.1 a.2) (word false o o o)

def chooseW (m : ℕ) := m*m*11+(m*11+4)

theorem choose_ok (g : Gauge K) (o : Fin m) (E F G : Relation m) :
    Yields g (choose o) (load E F G) (Found (targets E F G)) (chooseW m) 0 := by
  have ha := Peek.arg (A := Loaded m) g (load E F G)
  have hb := ha.left.right.cost (small _ G)
  have hc := ha.right.cost (small _ (paths E F))
  have hf := Yields.seek (q := fun a : Fin m × Fin m => recover a.1 a.2) (r := word false o o o)
    (fun a : Fin m × Fin m => (entry hc a.1 a.2).both (entry hb a.1 a.2))
    (fun a h => recover_ok g a.1 a.2 h.1 h.2)
    (fun hn => ⟨_,(word_ok ..).weaken (by omega) le_rfl,by simp,
      fun _ i t j h => hn (i,j) ⟨⟨t,h.1,h.2.1⟩,h.2.2⟩⟩)
  rw [Fintype.card_prod,Fintype.card_fin] at hf
  exact hf

def find (o : Fin m) (q : Product m) : Code (Three m) (Result m) :=
  .keep (.seq (.seq .arg .fst) q) (choose o)

def input (E F G : Relation m) : Three m K := ((Scc.bits E,Scc.bits F),Scc.bits G)

theorem find_ok (hq : Valid q w) (g : Gauge K) (o : Fin m) (E F G : Relation m) :
    Yields g (find o q) (input E F G) (Found (targets E F G)) (w+chooseW m) 0 := by
  have hx := Peek.arg (A := Three m) g (input E F G)
  have hu := hx.left.cost (h := 0) ⟨small g E,small g F⟩
  exact (Yields.keep (hu.seq (hq K g E F)) (choose_ok g o E F G)).weaken (W := w+chooseW m) (H := 0) (by omega) le_rfl

end Rank2.Internal.BoolMM
