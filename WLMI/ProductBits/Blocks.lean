import WLMI.ProductBits.Literals

/-!
# Partial evaluation of a block formula

The two nested sums in the encoding and the single sum in decoding
are the sums of the actual `MM.sigma` calls. We permit arbitrary subsets
of summands, which cover each fold suffix as well as individual terms.
-/
noncomputable section
namespace WLMI.ProductBits.Fixed
open WLMI.Height WLMI.PivotBits WLMI.MM Finset
variable {K : Type} [Field K] {a b c d m n k s t B u : ℕ}
    {S T C : K → Prop} {g : Gauge K}

theorem sigma_suffix {f : Fin n → K} {xs : List (Fin n)} (h : xs.Nodup) :
    xs.foldr (fun i z => f i + z) 0 = ∑ i ∈ xs.toFinset, f i := by
  simpa only [List.sum_eq_foldr,List.foldr_map] using (List.sum_toFinset f h).symm

def encoded (P : Coeff a b d) (X : Tab K (a*m) (b*n)) (r : Fin d)
    (i : Fin m) (j : Fin n) (I : Finset (Fin a)) (J : Finset (Fin b)) :=
  ∑ p ∈ I, ∑ q ∈ J, (P r (p,q):K)*X (finProdFinEquiv (p,i)) (finProdFinEquiv (q,j))

def decoded (R : Coeff a b d) (W : Fin d → Tab K m n) (i : Fin (a*m)) (j : Fin (b*n))
    (D : Finset (Fin d)) :=
  let p := finProdFinEquiv.symm i
  let q := finProdFinEquiv.symm j
  ∑ r ∈ D, (R r (p.1,q.1):K)*W r p.2 q.2

theorem card_le (I : Finset (Fin a)) : I.card ≤ a := by
  simpa only [Fintype.card_fin] using card_le_univ I

theorem encoding {P : Coeff a b d} {X : Tab K (a*m) (b*n)}
    (hp : weight P ≤ B) (hx : ∀ i j, Gate S (Literal B) s (X i j))
    (r : Fin d) (i : Fin m) (j : Fin n) (I : Finset (Fin a)) (J : Finset (Fin b)) :
    Gate S (Literal B) (s+1+b+a) (encoded P X r i j I J) := by
  have h (p q) : Gate S (Literal B) (s+1)
      ((P r (p,q):K)*X (finProdFinEquiv (p,i)) (finProdFinEquiv (q,j))) :=
    (hx _ _).mul (literal hp r (p,q))
  have h₁ := card_le I
  have h₂ := card_le J
  exact (Gate.sum I (fun p _ => Gate.sum J (fun q _ => h p q))).mono (by omega)

theorem linear {P : Coeff a b d} {X : Tab K (a*m) (b*n)}
    (hp : weight P ≤ B) (hx : ∀ i j, Gate S (Literal B) s (X i j))
    (r : Fin d) (i : Fin m) (j : Fin n) :
    Gate S (Literal B) (s+1+b+a) (linearBlock P X r i j) :=
  encoding hp hx r i j univ univ

theorem decoding {R : Coeff a b d} {W : Fin d → Tab K m n}
    (hr : weight R ≤ B) (hw : ∀ r i j, Gate S (Literal B) t (W r i j))
    (i : Fin (a*m)) (j : Fin (b*n)) (D : Finset (Fin d)) :
    Gate S (Literal B) (t+1+d) (decoded R W i j D) := by
  let p := finProdFinEquiv.symm i
  let q := finProdFinEquiv.symm j
  have h (r) : Gate S (Literal B) (t+1) ((R r (p.1,q.1):K)*W r p.2 q.2) :=
    (hw _ _ _).mul (literal hr r (p.1,q.1))
  exact (Gate.sum D (fun r _ => h r)).mono (Nat.add_le_add_left (card_le D) _)

theorem gather {R : Coeff a b d} {W : Fin d → Tab K m n}
    (hr : weight R ≤ B) (hw : ∀ r i j, Gate S (Literal B) t (W r i j))
    (i : Fin (a*m)) (j : Fin (b*n)) :
    Gate S (Literal B) (t+1+d) (gatherBlock R W i j) :=
  decoding hr hw i j univ

def Products (S T C : K → Prop) (s : ℕ) (x : K) :=
  ∃ v w, Gate S C s v ∧ Gate T C s w ∧ x=v*w

def Signals (S T C : K → Prop) (s t : ℕ) (x : K) :=
  (Gate S C s x ∨ Gate T C s x) ∨ Gate (Products S T C s) C t x

theorem elementary {X : Tab K m k} {Y : Tab K k n}
    (hx : ∀ i j, Gate S C s (X i j)) (hy : ∀ i j, Gate T C s (Y i j))
    (i : Fin m) (j : Fin n) (I : Finset (Fin k)) :
    Gate (Products S T C s) C k (∑ l ∈ I, X i l * Y l j) := by
  have h (l : Fin k) : Gate (Products S T C s) C 0 (X i l * Y l j) :=
    .read ⟨_,_,hx _ _,hy _ _,rfl⟩
  exact (Gate.sum I (fun l _ => h l)).mono (by rw [zero_add]; exact card_le I)

theorem exact_product {X : Tab K m k} {Y : Tab K k n}
    (hx : ∀ i j, Gate S C s (X i j)) (hy : ∀ i j, Gate T C s (Y i j))
    (i : Fin m) (j : Fin n) :
    Gate (Products S T C s) C k (MM.mul X Y i j) :=
  elementary hx hy i j univ

def bill (g : Gauge K) (B u s t : ℕ) :=
  let h := u+s*(B+g.loss+1)
  (h+h+g.loss)+(h+h+g.loss+t*(B+g.loss+1))+g.loss

theorem signals_height (hs : Joint g S u) (ht : Joint g T u) (hc : Joint g C B) (s t : ℕ) :
    Joint g (Signals S T C s t) (bill g B u s t) := by
  have x : Joint g (Gate S C s) _ := hs.advance hc (fun _ h => h)
  have y : Joint g (Gate T C s) _ := ht.advance hc (fun _ h => h)
  have z : Joint g (Gate (Products S T C s) C t) _ :=
    bilinear (S':=Gate S C s) (C':=Gate T C s) (s:=s) (t:=t)
      hs ht hc (fun _ h => h) (fun _ h => h) (fun _ h => h)
  exact (x.both y).both z

end WLMI.ProductBits.Fixed
