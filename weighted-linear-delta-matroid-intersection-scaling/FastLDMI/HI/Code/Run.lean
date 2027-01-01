import FastLDMI.HI.Code.Cost

/-!
# Execution rules of the costed pseudocode

The result function and the time function are simultaneous indices.
Every rule has both indices fixed by the code of its children. There
is no rule for lifting arbitrary functions, changing charges, or
charging by an external upper bound. The only loops with a private
mutable buffer are bit marking, array scatter and the coupled prefix
and distribution passes of the stable sort. All other arrays are
immutable and shareable by reference.
-/
namespace FastLDMI.HI.Code
open LDMI Finset Sum
variable {T I R K A B U : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]

inductive Run (z : Schedule T I R) (K : Type) [Field K] [DecidableEq K] :
    {A B : Type} → (A → B) → (A → ℕ) → Prop where
  | cell {A B n} {f : A → B} (p : Cell z K f n) : Run z K f p.time
  | seq {A B C} {f : A → B} {g : B → C} {t u} :
      Run z K f t → Run z K g u →
      Run z K (fun x => g (f x)) (fun x => t x + u (f x) + 1)
  | pair {A B C} {f : A → B} {g : A → C} {t u} :
      Run z K f t → Run z K g u →
      Run z K (fun x => (f x,g x)) (fun x => t x + u x + 2)
  | branch {A B} {p : A → Prop} [DecidablePred p] {f g : A → B} {t u v} :
      Run z K p t → Run z K f u → Run z K g v →
      Run z K (fun x => if p x then f x else g x)
        (fun x => t x + 1 + if p x then u x else v x)
  | option {A B C} {p : A → Option C} {f : A → B} {g : A × C → B} {t u v} :
      Run z K p t → Run z K f u → Run z K g v →
      Run z K (fun x => match p x with | none => f x | some y => g (x,y))
        (fun x => t x + 3 + match p x with | none => u x | some y => v (x,y))
  | cases {A B C D} {p : A → C ⊕ D} {f : A × C → B} {g : A × D → B} {t u v} :
      Run z K p t → Run z K f u → Run z K g v →
      Run z K (fun x => match p x with | inl y => f (x,y) | inr y => g (x,y))
        (fun x => t x + 3 + match p x with | inl y => u (x,y) | inr y => v (x,y))
  | indices {A U} (s : Lane T I R U) :
      Run z K (fun _ : A => (s.axis z).indices) (fun _ => 1)
  | interval {A} {lo hi : A → ℕ} {t u} :
      Run z K lo t → Run z K hi u →
      Run z K (fun x => HI.interval (lo x) (hi x))
        (fun x => t x + u x + 4 + (hi x-lo x)*4)
  | vector {A B U} (s : Lane T I R U) {f : A × U → B} {t} :
      Run z K f t →
      Run z K (fun x i => f (x,i)) (fun x => visit (s.axis z).indices (fun i => t (x,i)))
  | ordinal {A U} [DecidableEq U] (s : Lane T I R U)
      (pos : ∀ n (h : n < (s.axis z).indices.length), orderOf (s.axis z) ((s.axis z).indices[n]) = n) :
      Run z K (fun _ : A => orderOf (s.axis z)) (fun _ => visit (s.axis z).indices (fun _ => 1))
  | mask {A U} [Fintype U] (s : Lane T I R U) {p : A × U → Prop} [DecidablePred p] {t} :
      Run z K p t →
      Run z K (fun x => univ.filter (fun i => p (x,i)))
        (fun x => 1 + visit (s.axis z).indices (fun i => t (x,i) + 2))
  | mark {A U} [DecidableEq U] (s : Lane T I R U) {l : A → List U} {t} :
      Run z K l t → Run z K (fun x => (l x).toFinset)
        (fun x => t x + markTime (s.axis z).len (l x))
  | map {A U B} {l : A → List U} {f : A × U → B} {t u} :
      Run z K l t → Run z K f u →
      Run z K (fun x => (l x).map (fun i => f (x,i)))
        (fun x => t x + visit (l x) (fun i => u (x,i) + 1))
  | filter {A U} {l : A → List U} {p : A × U → Prop} [DecidablePred p] {t u} :
      Run z K l t → Run z K p u →
      Run z K (fun x => (l x).filter (fun i => p (x,i)))
        (fun x => t x + visit (l x) (fun i => u (x,i) + 3))
  | collect {A U B} {l : A → List U} {f : A × U → Option B} {t u} :
      Run z K l t → Run z K f u →
      Run z K (fun x => (l x).filterMap (fun i => f (x,i)))
        (fun x => t x + visit (l x) (fun i => u (x,i) + 3))
  | any {A U} {l : A → List U} {p : A × U → Prop} [DecidablePred p] {t u} :
      Run z K l t → Run z K p u →
      Run z K (fun x => (l x).any (fun i => p (x,i)) = true)
        (fun x => t x + visit (l x) (fun i => u (x,i) + 1))
  | all {A U} {l : A → List U} {p : A × U → Prop} [DecidablePred p] {t u} :
      Run z K l t → Run z K p u →
      Run z K (fun x => (l x).all (fun i => p (x,i)) = true)
        (fun x => t x + visit (l x) (fun i => u (x,i) + 1))
  | sum {A} {l : A → List ℤ} {t} :
      Run z K l t → Run z K (fun x => (l x).sum) (fun x => t x + visit (l x) (fun _ => 1))
  | seek {A U B} {l : A → List U} {f : A × U → Option B} {t u} :
      Run z K l t → Run z K f u →
      Run z K (fun x => HI.seek (fun i => f (x,i)) (l x))
        (fun x => t x + 2 + searchTime (fun i => f (x,i)) (fun i => u (x,i)) (l x))
  | fold {A U B} {l : A → List U} {b : A → B} {f : (A × U) × B → B} {t u v} :
      Run z K l t → Run z K b u → Run z K f v →
      Run z K (fun x => (l x).foldr (fun i s => f ((x,i),s)) (b x))
        (fun x => t x + u x + 2 +
          foldTime (fun i s => f ((x,i),s)) (fun i s => v ((x,i),s)) (b x) (l x))
  | repeat {A B C} {fuel : A → ℕ} {b : A → B} {f : B → B ⊕ C} {t u v} :
      Run z K fuel t → Run z K b u → Run z K f v →
      Run z K (fun x => repeatStep f (fuel x) (b x))
        (fun x => t x + u x + 2 + repeatTime f v (fuel x) (b x))
  | scatter {A U B} {l : A → List U} {b : A → B} {i : A × U → ℕ}
      {f : (A × U) × B → B} {t u v w} :
      Run z K l t → Run z K b u → Run z K i v → Run z K f w →
      Run z K (fun x => Code.scatter (fun j => i (x,j)) (fun j a => f ((x,j),a)) (b x) (l x))
        (fun x => t x + u x + 2 + scatterTime (fun j => i (x,j)) (fun j => v (x,j))
          (fun j a => f ((x,j),a)) (fun j a => w ((x,j),a)) (b x) (l x))
  | directory {A} {a : A → ℕ → Option (V T I R)} {b c : A → ℕ → ℕ} {t u v} :
      Run z K a t → Run z K b u → Run z K c v →
      Run z K (fun x => Directory.mk (a x) (b x) (c x)) (fun x => t x + u x + v x + 3)
  | lookup {A} {a : A → ℕ → Option (V T I R)} {i : A → ℕ} {t u} :
      Run z K a t → Run z K i u → Run z K (fun x => a x (i x)) (fun x => t x + u x + 3)
  | bins {A} {k : A → V T I R → ℕ} {l : A → List (V T I R)} {h : A → ℕ → ℕ}
      {n : A → ℕ} {t u v w} :
      Run z K k t → Run z K l u → Run z K h v → Run z K n w →
      (∀ x, ∀ i ∈ l x, k x i ≤ n x) →
      Run z K (fun x => Bins.scatter (k x) (l x) (Bins.offsets (h x) (n x)) (fun _ => 0))
        (fun x => t x + u x + v x + w x + offsetsTime (n x) + distributeTime z.axis.len (l x))
  | refresh {A} {b : A → Mat (V T I R) K} {s : A → Finset (V T I R)}
      {f : (A × V T I R) × V T I R → K} {t u v} :
      Run z K b t → Run z K s u → Run z K f v →
      Run z K (fun x => HI.refresh (b x) (s x) (fun i j => f ((x,i),j)))
        (fun x => t x + u x + refreshTime z.axis.indices (s x) (fun i j => v ((x,i),j)))

end FastLDMI.HI.Code
