import NR53.PageSaved
import NR53.BookJumpMask
import NR53.BookLayer

/-! The interface for the page reached after a routing step. The query vanishes on a specified earlier prefix. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Packing
open Matrix Finset
variable {F : Type} [Field F]
open Skew Skew.Hubs Skew.Fan Force Front
variable {n : ℕ} {U H : Type} {D : Skew.Family F (Fin n) U} {R : Hubs D H}
  {S : Set H} {i j : Fin n}
open Recovery Recovery.Book
variable {b : Bool}
open Recovery.Groups Recovery.Pins
variable {g : Grid F} {v : Mem ℤ} {l : Mem Pointer} {t : ℕ} {u : Bool}
open Wedge Wedge.Recover Substitute Substitute.Pool Recovery.Labels
variable {p key id₀ : ℕ} {C : Mem Card} {a : Argument F} {w : Mem F}
variable {π σ : Fin n → ℤ} {γ : Fin n → Bool} {pin : Fin n}
open scoped Classical
variable {Z : Region} {d : H → Option Z.H}
variable [Fintype U] {G : R.Resolution} {k : H} {Q : H → Tagged F (Fin n) (Fin p)} 
  {A : Form F (Fin n → F)} {z : Fin n → F} {c e : ℤ}
variable [DecidableEq F] {B : Recovery.Book F} {W : Set ℕ} {s : ℕ} {ρ : Fin n → ℤ}
variable {T P : Tagged F (Fin n) (Fin p)} {M L J : Set (Fin n)} {V : Set ℕ}
  {y : Mem Selector} {B' : Recovery.Book F} {r : ℕ}

def Outlet (T : Tagged F (Fin n) (Fin p)) (pin : Fin n) (M J : Set (Fin n)) 
    (π σ : Fin n → ℤ) (Z : Region) (B : Recovery.Book F) (W : Set ℕ) (s : ℕ) :=
  ∀ (a : Argument F), initial a = Z.m → count a = p → branch a = true →
    (route a).1.2.1.2.1 = s → Set.EqOn B (route a).1.2.2 W → 
    ∀ c e, Query π σ pin M c e (atN n (route a).2) →
      (∀ i ∈ J, atN n (route a).2 i = 0) →
      Serves a Z (responseTo T pin (route a).2)

theorem Outlet.keep (h : Outlet T pin M J π σ Z B W s) (e : Set.EqOn B B' W)
    (t : W ⊆ V) : Outlet T pin M J π σ Z B' V s :=
  fun a m u b v g => h a m u b v (e.trans (g.mono t))

theorem Layer.outlet (h : Layer G k pin π σ Q Z d key C g w)
    (lim : p ≤ Z.N) (data : B s = storeSeed (seed n key pin.val C g w l))
    (fresh : s ∉ W) 
    (next : ∀ B' : Recovery.Book F, Set.EqOn B B' W → ∀ v : Mem F, 
      (∀ i ∈ J, atN n v i = 0) → Requests G k π σ Q Z d l v B')
    (add : ∃ t, ∀ i : Fin n, G.together k (R.ofAxis i) → i ≠ pin → ρ i = π i + t) :
    Outlet (mount G k pin z A Q) pin {i | G.together k (R.ofAxis i)} J ρ σ Z B (insert s W) s := by
  intro a m u b v eq c e q zero
  have read : page (route a) = storeSeed (seed n key pin.val C g w l) := by
    rw [page,v]
    exact (eq (Set.mem_insert s W)).symm.trans data
  obtain ⟨c',t⟩ := query_of_add q add
  apply h.serve read m lim u b t 
  exact next _ ((eq.mono (Set.subset_insert _ _)).trans
    (before_load (a:=route a) (v.symm ▸ fresh))) _ zero

/-! A routed chain of layers. An entry describes the whole prefix at its depth and identifies the axes protected by the mask. -/
structure Strand (T : Tagged F (Fin n) (Fin p)) (pin : Fin n) (M : Set (Fin n)) (π σ : Fin n → ℤ)
    (Z : Region) (B : Recovery.Book F) (W : Set ℕ) (y : Mem Selector) (r : ℕ) : Prop where
  top : ∀ i ∈ M, (y i.val).1 ≤ r
  path : ∀ i ∈ M, i ≠ pin → ∃ (P : Tagged F (Fin n) (Fin p)) (ρ : Fin n → ℤ)
    (L J : Set (Fin n)), 
    (∀ j, j ∈ L ↔ j ∈ M ∧ (y j.val).1 ≤ (y i.val).1) ∧ 
    (∀ j ∈ J, j ∈ M ∧ (y j.val).1 < (y i.val).1) ∧
    Realizes ρ σ (forget P) (stars F pin L) ∧ Extends pin P T ρ π L M ∧ 
    Outlet P pin L J ρ σ Z B W (y i.val).2

theorem Strand.start (h : Outlet T pin M ∅ π σ Z B W s)
    (t : Realizes π σ (forget T) (stars F pin M))
    (u : ∀ i ∈ M, y i.val = (0,s)) :
    Strand T pin M π σ Z B W y 0 := by
  refine ⟨fun i b => by rw [u i b],fun i b _ => ?_⟩
  rw [u i b]
  refine ⟨T,π,M,∅,fun j => ⟨fun w => ⟨w,?_⟩,And.left⟩,fun _ v => False.elim v,
    t,Extends.refl _ _ _ _,h⟩
  rw [u j w]

theorem Strand.keep (h : Strand T pin M π σ Z B W y r) (eq : Set.EqOn B B' W) 
    (s₀ : W ⊆ V) :
    Strand T pin M π σ Z B' V y r := by
  refine ⟨h.top,fun i b c => ?_⟩
  obtain ⟨A,k,X,H,j,t,u,x,v⟩ := h.path i b c
  exact ⟨A,k,X,H,j,t,u,x,v.keep eq s₀⟩

theorem Strand.advance (h : Strand P pin M ρ σ Z B W y r) (e : Extends pin P T ρ π M M) :
    Strand T pin M π σ Z B W y r := by
  refine ⟨h.top,fun i b c => ?_⟩
  obtain ⟨A,k,X,H,j,t,u,x,v⟩ := h.path i b c
  exact ⟨A,k,X,H,j,t,u,x.trans e,v⟩

/-! A fixed-size routing header with one shared handle to the table of selectors. -/
def junction (F : Type) [Field F] (n : ℕ) (y : Mem Selector) : Page F :=
  ((n,0,false),((0,0),(0,0),(0,0,0),fun _ _ => 0,fun _ => (0,false,0),fun _ => 0,
    fun _ => (false,0)),((fun _ => 0),fun _ => 0),(0,fun _ => spare),y,fun _ => (false,0,0))

theorem fixed_junction : Fixed F (fun x : ℕ × Mem Selector => junction F x.1 x.2) := by
  have x := Fixed.var (F:=F) (X:=ℕ × Mem Selector)
  have s := Fixed.num (F:=F) (X:=ℕ × Mem Selector) 0
  have d := Fixed.bit (F:=F) (X:=ℕ × Mem Selector) false
  have e := Fixed.lit (F:=F) (X:=ℕ × Mem Selector) 0
  have q := Fixed.int (F:=F) (X:=ℕ × Mem Selector) 0
  have f := x.fst.pair (s.pair d)
  have j := (s.pair s).pair ((s.pair s).pair ((s.pair (s.pair s)).pair 
    (e.empty.empty.pair ((s.pair (d.pair s)).empty.pair (s.empty.pair (d.pair s).empty)))))
  have g := (d.pair (d.pair d)).pair (s.pair (q.pair (d.pair s)))
  exact f.pair (j.pair ((s.empty.pair s.empty).pair 
    ((s.pair g.empty).pair (x.snd.pair (d.pair (s.pair s)).empty))))

/-! Route the query to its first affected saved layer, prove that protected entries vanish, and lift the resulting shot without changing its labels. -/
set_option maxHeartbeats 600000 in
theorem Strand.route_call (h : Strand T pin M π σ Z B W y r)
    (mass : initial a = Z.m) (names : count a = p) (on₀ : branch a = true)
    (steps : dispatch a = true) (width : Book.len a = n)
    (read : selector a = y) (eq : Set.EqOn B a.1.2.2 W)
    (q : Query π σ pin M c e (atN n a.2)) :
    Serves a Z (responseTo T pin a.2) := by
  obtain ⟨i,t,w,m,u,f,b⟩ := first_layer steps width q
  obtain ⟨P,ρ,L,J,s,j,v,x,o⟩ := h.path i t w
  have k : prefixAxes a M i = L := by
    ext r
    rw [prefixAxes,read,s]
    rfl
  rw [k] at f b
  obtain ⟨c',g⟩ := x.query q u f b
  have ptr : (route a).1.2.1.2.1 = (y i.val).2 := by rw [m,read];rfl
  have book : Set.EqOn B (route a).1.2.2 W := by rw [m];exact eq
  apply (o a mass names on₀ ptr book c' e g ?_).mono (fun _ a₀ => x.shot v g b a₀)
  intro l l₀
  rw [m]
  change atN n (mask a (selector a i.val).1) l = 0
  rw [atN,Book.mask,tab_in _ _ (show l.val < Book.len a by rw [width]; exact l.isLt),
    read,ite_eq_right (j _ l₀).2.ne]

/-! Add one layer, reusing all earlier addresses. Only new axes receive the new depth and record pointer. -/
theorem Strand.splice {u : Mem Selector} (h : Strand P pin L ρ σ Z B W y r)
    (ext : Extends pin P T ρ π L M) (q : Realizes π σ (forget T) (stars F pin M))
    (t : Outlet T pin M L π σ Z B W s) 
    (same : ∀ i ∈ L, u i.val = y i.val)
    (next : ∀ i ∈ M, i ∉ L → u i.val = (r+1,s)) :
    Strand T pin M π σ Z B W u (r+1) := by
  have all (i : Fin n) (b : i ∈ M) : (u i.val).1 ≤ r+1 := by
    by_cases v : i ∈ L
    · rw [same i v]
      exact (h.top i v).trans (Nat.le_succ _)
    rw [next i b v]
  refine ⟨all,fun i b c => ?_⟩
  by_cases v : i ∈ L
  · obtain ⟨A,k,X,J,e,f,p,w,g⟩ := h.path i v c
    rw [same i v]
    refine ⟨A,k,X,J,fun j => ?_,fun j m => ?_,p,w.trans ext,g⟩
    · rw [e]
      by_cases l : j ∈ L
      · rw [same _ l]
        exact ⟨fun m => ⟨ext.sub l,m.2⟩,fun m => ⟨l,m.2⟩⟩
      refine ⟨fun m => (l m.1).elim,fun m => ?_⟩
      have z := m.2
      rw [next j m.1 l] at z
      exact (Nat.not_succ_le_self r (z.trans (h.top i v))).elim
    obtain ⟨l,a⟩ := f j m
    rw [same _ l]
    exact ⟨ext.sub l,a⟩
  rw [next i b v]
  refine ⟨T,π,M,L,fun j => ⟨fun m => ⟨m,all j m⟩,And.left⟩,fun j u => ?_,q,Extends.refl _ _ _ _,t⟩
  rw [same j u]
  exact ⟨ext.sub u,Nat.lt_succ_of_le (h.top j u)⟩

/-! Validation of long chains with column additions. If the test vanishes on the old part, only a row tip can enter that part. -/
theorem rows_access {x : Pointer} 
    (h : Access P pin L ρ σ x (some Z) Z.m B)
    (r : Realizes ρ σ (forget P) (stars F pin L))
    (ext : Extends pin P T ρ π L M)
    (q : ∀ i ∈ M, σ i = 1 → i ∈ L) :
    AtSign T pin M π σ x (some Z) Z.m B 1 := by
  intro v c t
  have s (i : Fin n) (e : i ∉ L) : atN n v i = 0 := by
    by_contra b
    obtain ⟨u,_,_,f⟩ := t.supported i b
    exact e (q i u f)
  obtain ⟨d,y⟩ := ext.query t t.nonzero s (fun _ _ => rfl)
  exact (h _ _ _ y).mono (fun _ a => ext.shot r y (fun _ _ => rfl) a)

/-! A layer of pure column pairs uses the lower record when recovery proceeds into an earlier component. -/
section
variable {j₀ : H} {Y : Z.H} {v₀ : Mem F}

theorem Layer.column (h : Layer G k pin π σ Q Z d key C g w)
    (a₀ : R.hub j₀ = pin)
    (dark : ∀ i, G.together k (R.ofAxis i) → R.ofAxis i ≠ j₀ → σ i = -1)
    (f₀ : ∀ i, R.ofAxis i = j₀ → atN n v₀ i = 0) :
    ColumnLayer R {j | G.together k j} j₀ σ (G.row k) (atN n v₀) := by
  obtain ⟨γ,_,_,_,s,t,y,_⟩ := h.saved
  refine ⟨?_,dark,?_,?_,f₀⟩
  · intro i _
    rw [s,sign]
    split <;> simp
  · intro i _ j _ u
    by_contra v
    rw [s,s,t i j v] at u
    cases e : γ i <;> simp [e,sign] at u
  intro i _ l
  by_contra b
  exact l (by rw [a₀,s,s,y i b])

set_option maxHeartbeats 600000 in
theorem Layer.shallow (h : Layer G k pin π σ Q Z d key C g w)
    (a₀ : R.hub j₀ = pin)
    (dark : ∀ i, G.together k (R.ofAxis i) → R.ofAxis i ≠ j₀ → σ i = -1)
    (f₀ : ∀ i, R.ofAxis i = j₀ → atN n v₀ i = 0)
    (child : d j₀ = some Y)
    (base : Access P pin L ρ σ (l pin.val) (some (Z.atNode Y)) Z.m B)
    (r₀ : Realizes ρ σ (forget P) (stars F pin L))
    (ext : Extends pin P (Q j₀) ρ π L {i | R.ofAxis i = j₀})
    (rows : ∀ i, R.ofAxis i = j₀ → σ i = 1 → i ∈ L)
    (other : ∀ j, G.together k j → j ≠ j₀ →
      Access (Q j) (R.hub j) {i | R.ofAxis i = j} π σ
        (l (R.hub j).val) ((d j).map Z.atNode) Z.m B) :
    Requests G k π σ Q Z d l v₀ B := by
  intro T f m u b
  by_cases i : R.tag u = j₀
  · have y : σ (R.tip u) = 1 := (h.column a₀ dark f₀).row f m ⟨u,b⟩ i
    rw [i,a₀,y,child]
    exact rows_access base r₀ ext rows
  exact (other _ (f u b) i).at_sign _

end

/-! One pointer and one selector handle suffice for an arbitrary number of same-pivot layers. -/
theorem Strand.access (h : Strand T pin M π σ Z B W y r) (lim : n ≤ 4 * (Z.m+p+1))
    (data : B s = junction F n y) :
    Book.available T pin M π σ (true,s,1) (some Z) Z.m B (insert s W) := by
  intro B' eq v c e q
  let a : Argument F := (((Z.m,p),(true,s,1),B'),v)
  have ptr : page a = junction F n y := (eq (Set.mem_insert _ _)).symm.trans data
  have k : dispatch a = true := by rw [dispatch,Book.root,ptr];rfl 
  have l : Book.len a = n := by
    rw [Book.len,Book.size,ptr]
    change (if n < 4 * (Z.m+p+1) then n else 4 * (Z.m+p+1)) = n
    split <;> omega
  have b : selector a = y := by rw [selector,ptr];rfl
  exact h.route_call rfl rfl rfl k l b (eq.mono (Set.subset_insert _ _)) q

end NR53.Packing
