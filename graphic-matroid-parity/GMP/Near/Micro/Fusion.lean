import GMP.Near.Micro.Compile

/-!
# From two linear passes to all strict predecessor counts

The two global tables are shared by every list. Only a pair of
indices is stored for each sorted sequence.
-/

namespace GMP.Near.Micro.Pred

def write (b : ℕ) (v : ℕ → ℕ) (i : ℕ) (s : Word) := (s.1+s.2*v i,s.2*b)

theorem write_eq (b n : ℕ) (v : ℕ → ℕ) :
    sweep (write b v) (0,1) n = (encode b v n,b^n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sweep,ih,write,Nat.pow_succ]; rfl

structure Valid (s A : ℕ) (c : Catalog) : Prop where
  chips : Built s c.1
  rank : Guide.Built A c.2

structure Prepared (b A a : ℕ) (v : ℕ → ℕ) (p : Word) : Prop where
  size : a ≤ A
  index : Index b a p.1 v
  exact : p.2 = Guide.book A b p.1 a v

variable {X : Type} {n : X → ℕ} {v : X → ℕ → ℕ} {x : X} {s A k a t : ℕ}
    {c : Catalog} {p : Word}

theorem Valid.fill (data : Valid s A c) (keys : Keys (s*k) (n x) (v x)) (le : n x ≤ A) :
    Prepared (s*k) A (n x) (v x) (Pred.fill k n v (c,x)) := by
  have h : (fun i y => delta k v ((c,x),i,y)) = action (s*k) (v x) := by
    funext i y
    simp only [delta,data.chips.difference,action]
  have g (m : ℕ) : (fun i y => add k v (((c,x),m),i,y)) =
      write (2^(A+1)) (compact (s*k) m (v x)) := by
    funext i y
    simp only [add,data.rank.header,Guide.header,data.chips.extract]
    rfl
  simp only [Pred.fill,h,g,write_eq]
  exact ⟨le,keys.index,rfl⟩

theorem Prepared.fits (ok : Prepared (s*k) A a (v x) p) :
    p.1 < 2^(s*k) ∧ p.2 < (2^(A+1))^A := by
  rw [ok.exact]
  exact ⟨ok.index.small,Guide.book_lt ok.index ok.size⟩

theorem Prepared.access (ok : Prepared (s*k) A a (v x) p) (data : Valid s A c)
    (fit : t < 2^(s*k)) :
    Boundary a (v x) t (Pred.access k v ((c,p.1,p.2,a,t),x)) := by
  rw [ok.exact]
  exact access_spec data.chips data.rank ok.index ok.size fit

end GMP.Near.Micro.Pred
