import NR53.HeldFrame
import NR53.HeldPair
import NR53.HeldPeelCost

/-! Transfer the entire support of a held pivot in one update. The mask is the support to be cleared, so all directions that stay must avoid references into the support. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Held
open Finset Windows.Pending
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k p i j h r s t w c : ℕ} {B A : Grid F}

section
variable {z : Frame F} {x : Stop F}
variable {b o : Bool} {D : Board F} {a d : Ray F} {L R : Basis F}
variable {u : Mem Bool}

def amounts (n : ℕ) (L : Basis F) := tab 0 n (fun i => (L i).2.2)
def cleared (n : ℕ) (L : Basis F) (u : Mem Bool) :=
  tab (site 0) n (fun i => if u i then site i else L i)

def shifted (z : Frame F) (b o : Bool) (r : ℕ) (u : Mem Bool) :=
  push z.1.1 z.1.2 z.2.1 b o r u (amounts (width z b) (side z b))

def release (z : Frame F) (b o : Bool) (r : ℕ) (u : Mem Bool) :=
  setSide z b (shifted z b o r u) (cleared (width z b) (side z b) u)

structure Single (z : Frame F) (b : Bool) (r : ℕ) (u : Mem Bool) : Prop where
  inside : r < width z b
  marked : ∀ i < width z b, u i = true →
    side z b i = site i ∨ side z b i = tilt i r (side z b i).2.2
  rest : ∀ i < width z b, u i = false →
    u (side z b i).1.1 = false ∧ u (side z b i).1.2 = false

theorem Fits.cleared (v : Fits n L) : Fits n (Held.cleared n L u) := by
  intro i l
  rw [Held.cleared,tab_in _ _ l]
  split
  · exact site_in l
  · exact v i l

theorem shifted_line (v : Stored z w) (l : i < width z b) (e : j < other z b) :
    line (shifted z b o r u) b i j = line z.2.1 b i j +
      coeff u (amounts (width z b) (side z b)) i * line z.2.1 b r j := by
  cases b
  · exact v.good.read_push (b:=false) (o:=o) (r:=r) (i:=j) (j:=i) e l
  · exact v.good.read_push (b:=true) (o:=o) (r:=r) (i:=i) (j:=j) l e

theorem Single.matches (a : Single z b r u) (v : Stored z w) :
    Matches z b (shifted z b o r u) (cleared (width z b) (side z b) u) := by
  intro i l j e
  rw [cleared,tab_in _ _ l]
  cases h : u i with
  | true =>
    rw [ite_eq_left rfl,probe_sites,shifted_line v l e,coeff,ite_eq_left h,amounts,tab_in _ _ l]
    rcases a.marked i l h with g|g
    · rw [g,probe_sites];simp [site]
    · conv => rhs;rw [g]
      simp [probe,apply4,site,mix,tilt]
  | false =>
    obtain ⟨g,q⟩ := a.rest i l h
    obtain ⟨m,n⟩ := v.fit b i l
    simp only [Bool.false_eq_true,↓reduceIte,probe,site,shifted_line v m e,
      shifted_line v n e,coeff,g,q,zero_mul,add_zero]

end

/-! A single push increases the maximum incidence at an axis by at most one, even for an arbitrary mask. For a scheduled block the sharper bound is provided by Schedule.ready. -/
section
variable {z : Board F} {b o : Bool} {a d : Ray F} {L R : Basis F}
variable {M : Grid Bool} {u : Mem Bool} {x y : Mem F} {H : Half F}

theorem sparse_mono (v : Windows.Sparse n k w M) :
    Windows.Sparse n k (w+1) M := fun j e => Nat.le_succ_of_le (v j e)

theorem sparse_grow (v : Windows.Sparse n k w M) :
    Windows.Sparse n (k+1) (w+1) (store M k u) := by
  intro j e
  let S := Windows.group k (fun i => M i j)
  refine le_trans (b:=#(insert k S)) (card_le_card ?_) ((card_insert_le _ _).trans
    (Nat.add_le_add_right (v j e) _))
  intro i l
  obtain ⟨f,g⟩ := Windows.mem_group.mp l
  by_cases a : i = k
  · exact mem_insert.mpr (.inl a)
  rw [store_other _ _ a] at g
  exact mem_insert.mpr (.inr (Windows.mem_group.mpr ⟨by omega,g⟩))

theorem light_mono (v : Light n w H) :
    Light n (w+1) H := ⟨sparse_mono v.1,sparse_mono v.2⟩

theorem light_grow (v : Light n w H) :
    Light n (w+1) (extend n H o u x y) := by
  cases o
  · exact ⟨sparse_mono v.1,sparse_grow v.2⟩
  · exact ⟨sparse_grow v.1,sparse_mono v.2⟩

theorem short_grow (v : Short n p w z) :
    Short n p (w+1) (push n p z b o r u x) := by
  cases b
  · exact ⟨light_mono v.1,light_grow v.2⟩
  · exact ⟨light_grow v.1,light_mono v.2⟩

end

/-! Correctness of the full transfer on either side, including storage bounds. The same equations apply with test rows in the rectangular board. -/
section
variable {z : Frame F} {x : Stop F}
variable {b o : Bool} {D : Board F} {a d : Ray F} {L R : Basis F}
variable {u : Mem Bool}

theorem Stored.release (v : Stored z w) :
    Stored (Held.release z b o r u) (w+1) :=
  v.change (D:=shifted z b o r u) v.good.more (short_grow v.short) (v.fit b).cleared

theorem Single.rectangular (e : Single z b r u) (v : Stored z w)
    (l : i < z.1.1) (g : j < z.1.2) :
    view (release z b o r u) i j = view z i j :=
  (e.matches v).view_eq v l g

@[simp] theorem release_mass :
    mass (release z b o r u).2.1 = mass z.2.1 + 1 :=
  mass_push (n:=z.1.1) (p:=z.1.2) (b:=b) (o:=o) (r:=r) (u:=u)
    (x:=amounts (width z b) (side z b))

end

/-! A full pivot transfer scans the affected side twice and reads the opposite line with its list charges. There is no multiplication by the number of marked targets in the snapshot cost. -/
section
variable {x : I → X} {rows cols : I → ℕ} {A₀ : I → Grid F}
  {T₀ : I → ℝ} {z : X → Board F} {g : X → Grid F}
variable {b o : X → Bool} {i j r t : X → ℕ} {a d : X → Ray F} {cap : I → ℕ}
variable {f : X → Frame F} {L : X → Basis F} {u : X → Mem Bool}

theorem release_paid (q : Fixed F f) (s : Fixed F b) (d : Fixed F o)
    (g : Fixed F r) (l : Fixed F u) (h : Budget T) (v : ∀ k, Stored (f (x k)) (cap k))
    (e : ∀ k, r (x k) < width (f (x k)) (b (x k)))
    (w : ∀ k, (other (f (x k)) (b (x k)):ℝ) * (cap k+1:ℝ) ≤ T k)
    (m : ∀ k, (width (f (x k)) (b (x k)):ℝ) ≤ T k) :
    Paid F x (fun k => release (f (x k)) (b (x k)) (o (x k)) (r (x k)) (u (x k))) T := by
  have a := fixed_side q s
  have c := s.branch q.fst.fst q.fst.snd
  have j := Fixed.var (F:=F) (X:=X × ℕ)
  have r' := (j.fst.seq a).get j.snd
  have vals := c.payTab (Fixed.lit 0) r'.snd.snd x h m
  have wipe := c.payTab (fixed_site (Fixed.num 0))
    (((j.fst.seq l).get j.snd).branch (fixed_site j.snd) r') x h m
  have y := Fixed.var (F:=F) (X:=X × Mem F)
  have p := push_paid (a:=fun k => (x k,amounts (width (f (x k)) (b (x k)))
    (side (f (x k)) (b (x k))))) (y.fst.seq q.fst.fst) (y.fst.seq q.fst.snd)
    (y.fst.seq q.snd.fst) (y.fst.seq s) (y.fst.seq d) (y.fst.seq g) (y.fst.seq l) y.snd h
    (fun k => ⟨(v k).good,(v k).short,e k⟩) w m
  have t := Fixed.var (F:=F) (X:=X × Board F × Basis F)
  exact (Paid.input.pair (((Paid.input.pair vals).seq p).pair wipe)).thenFixed
    (fixed_setSide (t.fst.seq q) (t.fst.seq s) t.snd.fst t.snd.snd) h

end

end NR53.Held
