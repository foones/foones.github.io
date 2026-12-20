# civ (browser version)

A single-player JavaScript port of the Rust game in `../civ`: the same
rules, map generator, computer players and text-mode screens, drawn with the
same 8x16 bitmap font on a canvas.

## Playing

Open `index.html` in a browser (double-clicking it works: there is nothing
to build or serve). Choose a civilization, your name and the number of
civilizations (3-7), and press `Enter`. Everything is played with the
keyboard; `?` or `F1` opens the civilopedia with the rules and every key.

The game is saved in the browser's local storage at the start of each of
your turns. When you open the page again, you can continue it or start a
new one.

## Display

The screen fills the window (press `F11` for the browser's full screen);
the browser zoom (Ctrl + / Ctrl -, Ctrl 0 to go back) then makes it bigger
or smaller, with scroll bars when it no longer fits. It is drawn at the
display's own resolution, one whole step bigger than needed, and scaled
down smoothly: the letters stay regular, with slightly soft edges.

`F2` switches to sizes in steps instead, where every pixel of the font is
the same whole number of screen pixels: the letters keep their exact shape,
but the screen fills the window only at some sizes (in-between sizes would
make some strokes thicker than others). The choice is remembered.

## Ships

Ships carry land units: Trireme 2, Caravel 3, Frigate 2, Galleon 4,
Transport 8 (Ironclads, Destroyers and Battleships carry none). Move a land
unit onto your ship at sea, or sentry it (`s`) in a city so that it boards
the next ship sailing from there. Units on board travel with the ship and
wake up when it enters a city or ends its move next to land (`x` wakes them
at any time). They cannot attack from the ship, do not defend it, and drown
if it sinks. The computer players use ships to settle other islands once
their own is full, and to look for such islands.

## Files

| File | Contents |
| --- | --- |
| `js/font.js` | The CP437 bitmap font |
| `js/tables.js` | Technologies, buildings, wonders, units and civilizations (generated from the Rust tables) |
| `js/rules.js` | Production, research, terrain, the spaceship |
| `js/map.js` | The cylindrical map and its random generator |
| `js/economy.js` | What each city works and produces |
| `js/game.js` | Game state, turns and every action (the Rust server) |
| `js/ai.js` | The computer players; they only use what their civilization has seen |
| `js/screen.js` | The character screen: a display list painted on the canvas at the display's resolution |
| `js/ui.js` | Map view, units, turn flow, saving |
| `js/views.js` | City view, menus, empire overview, setup, prompts, log, end of the game |
| `js/help.js` | The civilopedia |

## Tests

They run in Node (18 or later), without a browser:

    node test/aigame.js [turns] [civs] [width] [height]   # computer players only
    node test/ui.js                                       # drives the interface with key presses
    node test/ships.js                                    # loading, sailing and unloading ships
