# First steps in Logos

This guide takes about half an hour and assumes that you have written a little code in some
language, or that you are patient. Each program below is complete. Paste it into the
[playground](https://nikanats.github.io/Logos/), or save it as `first.lg` and run
`logos first.lg`. What it prints is shown under it.

## 1. Say something

```logos
proclaim "Peace be with you.";
```

```text
☩ Peace be with you.
```

`proclaim` prints a value. A statement ends with a semicolon, and text goes in double quotes.
A line may end with a comment, after `//` or `#`.

## 2. Remember something

```logos
inscribe candles = 3;
amend candles = candles + 2;
proclaim candles;

inscribe name: Text = "Anthony";
proclaim intone "{name} lit {candles} candles.";
```

```text
☩ 5
☩ Anthony lit 5 candles.
```

`inscribe` creates a variable and `amend` changes one that exists. The two words are separate
so that a misspelt name is an error, never a new variable.

`: Text` declares a type. It is optional. Once declared, Logos refuses any other type of value.
The types that you will meet first are `HolyInt` (whole numbers), `HolyFloat` (decimals),
`Text` and `Bool`, whose two values are `Verily` and `Nay`.

`intone` marks a text with holes: whatever stands in `{…}` is worked out and put in its place.

## 3. Decide

```logos
inscribe hour = 19;

discern (hour < 12) {
    proclaim "Matins";
} otherwise discern (hour < 18) {
    proclaim "The hours";
} otherwise {
    proclaim "Vespers";
} amen
```

```text
☩ Vespers
```

`discern` is *if* and `otherwise` is *else*. The block is sealed by one `amen`, however many
branches it has. Compare with `is`, `is not`, `<`, `>`, `<=` and `>=`, and combine with `and`,
`or` and `not`.

## 4. Repeat

A `litany` visits each item of a list, which Logos calls a Procession. A `chant` repeats while
its condition holds.

```logos
litany saint in ["Basil", "Gregory", "John"] {
    proclaim saint;
} amen

inscribe bell = 1;
chant bell <= 3 {
    proclaim intone "Bell {bell}";
    amend bell = bell + 1;
} amen
```

```text
☩ Basil
☩ Gregory
☩ John
☩ Bell 1
☩ Bell 2
☩ Bell 3
```

`dismiss;` leaves a loop early. `again;` goes on to its next round.

## 5. Name a piece of work

```logos
mystery fahrenheit(celsius: HolyFloat) -> HolyFloat {
    offer celsius * 9 / 5 + 32;
} amen

proclaim fahrenheit(20);
```

```text
☩ 68.0
```

A function is a `mystery`, and `offer` returns its result. The types are optional here too.

## 6. Keep things together

```logos
icon Monk {
    name: Text;
    prayers: HolyInt;
} amen

inscribe paisios = write Monk { name = "Paisios", prayers = 0 };
amend paisios.prayers = paisios.prayers + 1;
proclaim paisios;

inscribe feasts = diptych { "Nativity": 12, "Annunciation": 3 };
amend feasts["Theophany"] = 1;
litany feast in feasts {
    proclaim intone "{feast}: month {feasts[feast]}";
} amen
```

```text
☩ Monk { name = "Paisios", prayers = 1 }
☩ Nativity: month 12
☩ Annunciation: month 3
☩ Theophany: month 1
```

An `icon` is a record: it has exactly the fields that you declare. A `diptych` pairs keys with
values and may grow.

## 7. Use the canon

```logos
tradition "std:processions" as Processions;
tradition "std:numeri" as Numeri;

inscribe days = [40, 7, 50];
proclaim Processions.sort(days);
proclaim Processions.sum(days);
proclaim Numeri.quotient(97, 7);
```

```text
☩ [7, 40, 50]
☩ 97
☩ 13
```

`tradition` imports a book. Those that begin with `std:` come with Logos, and
[the API reference](CANON_API_REFERENCE.md) lists them. A path such as `"parish.lg"` imports a
file of your own.

## 8. When something goes wrong

```logos
vigil {
    proclaim 1 / 0;
} confess fault {
    proclaim "Caught: " + fault;
} amen
```

```text
☩ Caught: Anathema: Division by zero.
```

`vigil` keeps watch over a block. If the block fails, the `confess` part runs with the message.

Without a vigil the program stops and shows the line, the calls that led to it and, when it can
tell what you meant, how to mend it.

## Where next

- Type `logos` alone to try things one line at a time. There, `help litany` explains a word.
- Read the [examples](../examples/), beginning with [`pascha.lg`](../examples/pascha.lg).
- [Pilgrim's Path](PILGRIMS_PATH.md) collects the idioms of larger programs.
- [The specification](FORMAL_LANGUAGE_SPEC.md) settles the details.
