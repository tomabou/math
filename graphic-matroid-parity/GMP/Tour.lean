import GMP.Tour.Canonical
import GMP.Tour.ExchangeTable
import GMP.Tour.ClassCount

/-!
# Permanent tours and graphic dictionaries

The scalar programs create the initial tour of a completed graphic basis,
store its history under simultaneous edge exchanges, and read individual
entries of the resulting fundamental matrices. `History.Snapshot.exchange`
combines basis exchange, rank transport, the entry formula, and the
amortized cost of one update. `Wiring.class_count` bounds the number of
different pairs of pieces containing the endpoints of tree chords.
-/
