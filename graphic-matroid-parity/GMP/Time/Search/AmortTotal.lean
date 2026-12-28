import GMP.Time.Search.AmortCatalog

/-!
# Work at a single visited station
-/

namespace GMP.Search.Amort

open GMP.Cost GMP.Graphic GMP.Cluster Geometry Wire Dials Schedule

variable {n m d k h i j c r b x y z u v t : ℕ} {X : Type} {lib : Desk.Library X}

theorem splitting (hn : 0 < n) :
    Depot.bill (rates n) ((nominal n).start 0) ≤ 10^20*(slots n*stride n) := by
  change 2500 + 3690*VEB.layers (2*n+1) + 65*columns n +
      5*Print.fee (Geometry.base (stride n)) (columns n) +
      (threshold n+3)*(85194+40*Time.width (threshold n+3)) ≤ _
  have := stride_pos n
  have x : 85194+40*Time.width (threshold n+3) ≤ 86000*stride n := by
    have := lookup_bits n
    omega
  have y : threshold n+3 ≤ 1*slots n := by have := (Dials.fits n).2; omega
  have := times y x
  have := veb_small hn
  have := columns_small n
  have := printing n
  have := Nat.le_mul_of_pos_left (stride n) (lt_of_lt_of_le (by decide) (slots_lb n))
  omega

theorem split_rate (hn : 0 < n) :
    Depot.rate (rates n) ((nominal n).start 0) ≤ (4*10^20)*stride n := by
  let b := Depot.bill (rates n) ((nominal n).start 0)
  have p := splitting hn
  have w : slots n ≤ 3*threshold n := by have := slots_lb n; unfold threshold; omega
  have e : 0 < threshold n := lt_of_lt_of_le (by decide) (Dials.fits n).1
  have j : b ≤ (3*10^20*stride n) * threshold n := by
    exact (p.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right (stride n) w))).trans_eq
      (by ac_rfl)
  have z := Nat.le_of_mul_le_mul_right ((Nat.div_mul_le_self b (threshold n)).trans j) e
  change b / threshold n+1 ≤ _
  have := stride_pos n
  omega

theorem per_visit (hn : 0 < n) :
    (nominal n).amount+5 ≤ (4*10^22)*stride n := by
  change 49 + (1469198+1400000*columns n+1208*VEB.layers (2*n+1)+
    96*Depot.rate (rates n) ((nominal n).start 0)) + 5 ≤ _
  have := split_rate hn
  have := stride_pos n
  have := veb_small hn
  have := columns_small n
  omega

theorem station (hn : 0 < n) : (nominal n).price ≤ 10^25*Time.width n := by
  have v : 4*visits n ≤ 4*visits n := le_rfl
  have t : 4319+280*stride n ≤ 4600*stride n := by have := stride_pos n; omega
  have := times v t
  have := times v (per_visit hn)
  have := visited hn
  have := Time.width_pos hn
  change 12+4*visits n*(4319+280*stride n)+4*visits n*((nominal n).amount+5) ≤ _
  omega

end GMP.Search.Amort

/-!
# Paying for opening every cluster, including unused rows
-/

namespace GMP.Search.Amort

open GMP.Cost GMP.Graphic GMP.Cluster Geometry Wire Dials Schedule

variable {n m d k h i j c r b x y z u v t : ℕ} {X : Type} {lib : Desk.Library X}

theorem start (hn : 0 < n) : (nominal n).initialFee+2 ≤ (3*10^21)*Time.width n := by
  change 256+16*columns n+378*VEB.layers (2*n+1)+
    Print.fee (Geometry.base (stride n)) (columns n)+6+2 ≤ _
  have := printing n
  have := sheets hn
  have := columns_small n
  have := veb_small hn
  have := stride_small hn
  have := Time.width_pos hn
  omega

theorem opened (s : Compact n m) : (nominal n).startFee ≤ 10^23*(m*Time.width n) := by
  have h : (nominal n).K+1 ≤ 18*m := by
    change 4*n+1+1 ≤ _
    have := s.reduced
    have := s.mpos
    omega
  have := times h (start s.npos)
  have := Nat.mul_pos s.mpos (Time.width_pos s.npos)
  unfold City.Station.startFee
  omega

theorem label_rate (s : Compact n m) :
    Tolls.rate (Tree.capacity n m) ≤ 654*Time.width n := by
  have := coarse s (x:=Tree.capacity n m) (by have := s.capacity; omega)
  have := Time.width_pos s.npos
  unfold Tolls.rate Screen.rate
  omega

theorem extra (s : Compact n m) :
    Coffer.extra (standard n m) ≤ 14000000*Time.width n := by
  have := coarse s (rooms s)
  have := columns_small n
  have := stride_small s.npos
  have := Time.width_pos s.npos
  change 700000 + 124*columns n + 40*Time.width (Calendar.rooms (standard n m)) ≤ _
  omega

theorem clock (s : Compact n m) :
    Calendar.base (standard n m) #[] ≤ 13000000*(m*Time.width n) := by
  have := columns_small n
  have := stride_small s.npos
  have := Nat.le_mul_of_pos_left (Time.width n) s.mpos
  have := Time.width_pos s.npos
  have := rooms s
  have := s.product
  change 240+37*Calendar.rooms (standard n m)+2*(1700+62*columns n+3004000*0) ≤ _
  omega

end GMP.Search.Amort

/-!
# The two local graph recorders and insertion of a complete signal
-/

namespace GMP.Search.Amort

open GMP.Cost GMP.Graphic GMP.Cluster Geometry Wire Dials Schedule

variable {n m d k h i j c r b x y z u v t : ℕ} {X : Type} {lib : Desk.Library X}

theorem recorder_price (n : ℕ) :
    Tide.rate Desk.localLibrary (slots n) (depth n) ≤ 10^9*stride n := by
  have u := stride_pos n
  have v : Desk.localLibrary.service.price = 5034 := rfl
  unfold Tide.rate Quay.tariff Quay.scale Hall.entryPrice Press.insertion Docket.entryPrice
    Harbor.rate Harbor.bond Sweep.rate Folio.charge Cert.per slots depth
  rw [v,Nat.log_pow (by decide)]
  omega

theorem wages (hn : 0 < n) (m : ℕ) :
    let E := standard n m
    Coffer.wage Desk.localLibrary E * (4*E.a.steps*700000) ≤ 10^18*Time.width n := by
  have x : 2*Tide.rate Desk.localLibrary (slots n) (depth n) ≤ 2000000000*stride n := by
    have := recorder_price n
    omega
  have y : 4*visits n*700000 ≤ 2800000*visits n := by omega
  have p := times x y
  rw [Nat.mul_comm (stride n)] at p
  have := visited hn
  change 2*Tide.rate Desk.localLibrary (slots n) (depth n)*(4*visits n*700000) ≤ _
  omega

theorem registration (s : Compact n m) :
    Bindery.rate Desk.localLibrary (standard n m) ≤ 10^32*Time.width n := by
  have w : Coffer.wage Desk.localLibrary (standard n m) *
      (4*(standard n m).a.steps*700000) ≤ 10^18*Time.width n := wages s.npos m
  have v : (standard n m).a.price ≤ 10^25*Time.width n := station s.npos
  have := extra s
  have := Time.width_pos s.npos
  unfold Bindery.rate Bindery.tariff Coffer.price
  omega

theorem reserve (s : Compact n m) :
    Purse.fee Desk.localLibrary (standard n m) (Tree.capacity n m) ≤
      2*10^32*Time.width n := by
  have := registration s
  have := label_rate s
  have := Time.width_pos s.npos
  unfold Purse.fee
  omega

end GMP.Search.Amort

/-!
# The setup bound for every compact instance
-/

namespace GMP.Search.Amort

open GMP.Cost GMP.Graphic GMP.Cluster Geometry Wire Dials Schedule

variable {n m d k h i j c r b x y z u v t : ℕ} {X : Type} {lib : Desk.Library X}

theorem funding (s : Compact n m) :
    Purse.startFee Desk.localLibrary (standard n m) n m #[] ≤
      10^34*(m*Time.width n) := by
  have r := times (show 2*m+n ≤ 6*m by have := s.reduced; omega) (registration s)
  have u := times s.capacity (reserve s)
  have t := times s.capacity (label_rate s)
  have := s.capacity
  have := s.product
  have := s.mpos
  have := clock s
  unfold Purse.startFee Motions.toll
  omega

def coefficient := 10^35 + miniature

theorem priced : Forge.Priced Desk.localLibrary coefficient := by
  intro n m s
  have y := pricing s
  have b := grid s
  have c := chart s
  have l := local_price s
  have a := opened s
  have h := funding s
  have nz := Nat.mul_pos s.mpos (Time.width_pos s.npos)
  rw [coefficient,Nat.mul_assoc,Nat.add_mul]
  unfold total
  omega

end GMP.Search.Amort

